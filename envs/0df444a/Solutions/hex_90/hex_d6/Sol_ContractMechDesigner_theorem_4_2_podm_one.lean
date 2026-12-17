-- Prove2me | solution 1 for ContractMechDesigner.theorem_4_2_podm_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:48:20.642184+00:00
-- url     : https://prove2.me/submissions/44243a13-96c5-4d97-9aa3-b05654562429

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace CMDAux
open ContractMechDesigner


/-- Support of a pushforward along a homeomorphism. -/
theorem mem_support_map_homeomorph (μ : Measure ℝ) (e : ℝ ≃ₜ ℝ) (x : ℝ) :
    x ∈ (μ.map e).support ↔ e.symm x ∈ μ.support := by
  have hmap : μ.map e = μ.map e.toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  constructor
  · intro h V hV
    have hU : e.symm ⁻¹' V ∈ nhds x := e.symm.continuous.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' (e.symm ⁻¹' V) = V := by
      ext y; simp
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = e ⁻¹' U := rfl
    rw [this]
    apply e.continuous.continuousAt.preimage_mem_nhds
    simpa using hU

/-- The map `c ↦ a - c` as a homeomorphism (its own inverse). -/
def negShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun c := a - c
  invFun c := a - c
  left_inv c := by simp
  right_inv c := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_negShift (μ : Measure ℝ) (a x : ℝ) :
    x ∈ (μ.map fun c => a - c).support ↔ a - x ∈ μ.support := by
  have : (fun c => a - c) = (negShift a : ℝ → ℝ) := rfl
  rw [this, mem_support_map_homeomorph]
  rfl

/-- The map `c ↦ (a j - c j)_j` as a homeomorphism of `Fin n → ℝ`. -/
def negShiftPi {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight fun j => negShift (a j)

theorem negShiftPi_apply {n : ℕ} (a c : Fin n → ℝ) :
    (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) c = fun j => a j - c j := rfl

theorem pi_map_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) :
    Measure.pi (fun j => (G j).map fun c => a j - c) =
      (Measure.pi G).map fun c => fun j => a j - c j := by
  rw [Measure.pi_map_pi (fun i => by fun_prop)]

theorem integral_pi_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    ∫ v, f v ∂(Measure.pi fun j => (G j).map fun c => a j - c) =
      ∫ c, f (fun j => a j - c j) ∂(Measure.pi G) := by
  rw [pi_map_negShift]
  have : (fun c : Fin n → ℝ => fun j => a j - c j) = (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) :=
    rfl
  rw [this, (negShiftPi a).isClosedEmbedding.integral_map]
  rfl



theorem measurable_density (μ : Measure ℝ) : Measurable (density μ) := by
  unfold density
  exact measurable_derivWithin_Ici _

theorem measurable_virtualValue (μ : Measure ℝ) : Measurable (virtualValue μ) := by
  unfold virtualValue
  have h1 : Measurable (cdf μ) := (cdf μ).mono.measurable
  exact measurable_id.sub ((measurable_const.sub h1).div (measurable_density μ))

theorem measurableSet_vvDomain (μ : Measure ℝ) : MeasurableSet (vvDomain μ) := by
  have h1 : Measurable (cdf μ) := (cdf μ).mono.measurable
  have : vvDomain μ = μ.support ∩ ({z | cdf μ z = 1} ∪ {z | 0 < density μ z}) := by
    ext z; simp only [vvDomain, mem_setOf_eq, mem_inter_iff, mem_union]
  rw [this]
  exact Measure.isClosed_support.measurableSet.inter
    ((measurableSet_eq_fun h1 measurable_const).union
      (measurableSet_lt measurable_const (measurable_density μ)))

theorem measurableSet_vwmWins {n : ℕ} (laws : Fin n → Measure ℝ) (i : Fin n) :
    MeasurableSet {v : Fin n → ℝ | vwmWins laws v i} := by
  have hD : ∀ j, MeasurableSet {v : Fin n → ℝ | v j ∈ vvDomain (laws j)} := fun j =>
    (measurable_pi_apply j) (measurableSet_vvDomain _)
  have hV : ∀ j, Measurable fun v : Fin n → ℝ => virtualValue (laws j) (v j) := fun j =>
    (measurable_virtualValue _).comp (measurable_pi_apply j)
  have e : {v : Fin n → ℝ | vwmWins laws v i} =
      {v | v i ∈ vvDomain (laws i)} ∩ {v | 0 ≤ virtualValue (laws i) (v i)} ∩
        (⋂ j, ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) ≤ virtualValue (laws i) (v i)})) ∩
        (⋂ j, ⋂ (_ : j < i), ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) < virtualValue (laws i) (v i)})) := by
    ext v
    simp only [vwmWins, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun j => (em _).elim (fun h => Or.inr (h3 j h)) Or.inl⟩,
        fun j hj => (em _).elim (fun h => Or.inr (h4 j hj h)) Or.inl⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun j hj => (h3 j).resolve_left (not_not.2 hj),
        fun j hji hj => (h4 j hji).resolve_left (not_not.2 hj)⟩
  rw [e]
  refine ((hD i).inter (measurableSet_le measurable_const (hV i))).inter
    (MeasurableSet.iInter fun j => (hD j).compl.union (measurableSet_le (hV j) (hV i))) |>.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hD j).compl.union (measurableSet_lt (hV j) (hV i)))



/-- The translation `w ↦ w + a` as a homeomorphism. -/
def addShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun w := w + a
  invFun w := w - a
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_add (μ : Measure ℝ) (a z : ℝ) :
    z ∈ (μ.map fun w => w + a).support ↔ z - a ∈ μ.support := by
  have hmap : μ.map (fun w => w + a) = μ.map (addShift a).toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  have hcont1 : Continuous fun w : ℝ => w + a := by fun_prop
  have hcont2 : Continuous fun w : ℝ => w - a := by fun_prop
  constructor
  · intro h V hV
    have hU : (fun w => w - a) ⁻¹' V ∈ nhds z := hcont2.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' ((fun w => w - a) ⁻¹' V) = V := by
      ext y; simp [addShift]
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = (fun w => w + a) ⁻¹' U := rfl
    rw [this]
    apply hcont1.continuousAt.preimage_mem_nhds
    simpa using hU

instance isProbabilityMeasure_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (μ.map fun w => w + a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem cdf_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    cdf (μ.map fun w => w + a) z = cdf μ (z - a) := by
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext w; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith

theorem cdf_map_add_fun (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    (cdf (μ.map fun w => w + a) : ℝ → ℝ) = fun z => cdf μ (z - a) := by
  funext z; exact cdf_map_add μ a z

theorem density_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    density (μ.map fun w => w + a) z = density μ (z - a) := by
  unfold density
  rw [cdf_map_add_fun, derivWithin_comp_sub_const]
  congr 1
  ext y
  simp only [Set.mem_vadd_set, mem_Ici, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩; linarith
  · intro hy; exact ⟨y + a, by linarith, by ring⟩

theorem virtualValue_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    virtualValue (μ.map fun w => w + a) z = virtualValue μ (z - a) + a := by
  unfold virtualValue
  rw [density_map_add, cdf_map_add]
  ring

theorem hazardRate_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    hazardRate (μ.map fun w => w + a) z = hazardRate μ (z - a) := by
  unfold hazardRate
  rw [density_map_add, cdf_map_add]

theorem mem_vvDomain_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    z ∈ vvDomain (μ.map fun w => w + a) ↔ z - a ∈ vvDomain μ := by
  simp only [vvDomain, mem_setOf_eq, mem_support_map_add, cdf_map_add, density_map_add]

theorem survival_map_add (μ : Measure ℝ) (a p : ℝ) :
    survival (μ.map fun w => w + a) p = survival μ (p - a) := by
  unfold survival
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext w; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith

theorem isRegular_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsRegular (μ.map fun w => w + a) ↔ IsRegular μ := by
  -- reduce both directions to a single implication applied with `a` and `-a`
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsRegular ν → IsRegular (ν.map fun w => w + b) := by
    intro ν _ b ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_vvDomain_map_add] at hx hy
      rw [virtualValue_map_add, virtualValue_map_add]
      have := h1 hx hy (by linarith)
      linarith
    · intro z hz hzv y hy
      rw [mem_support_map_add] at hz hy
      rw [mem_vvDomain_map_add] at hzv
      have := h2 _ hz hzv _ hy
      linarith
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

theorem isMHR_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsMHR (μ.map fun w => w + a) ↔ IsMHR μ := by
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsMHR ν → IsMHR (ν.map fun w => w + b) := by
    intro ν _ b h x hx y hy hxy
    simp only [mem_setOf_eq, mem_support_map_add, cdf_map_add] at hx hy
    rw [hazardRate_map_add, hazardRate_map_add]
    exact h hx hy (by linarith)
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

/-- The contracted law is the contribution law translated by `⟨t, γ_i⟩ − r_i`. -/
theorem contractedLaw_eq_map {n m : ℕ} (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    contractedLaw I t i = (contribLaw I i).map fun w => w + (payment I t i - reward I i) := by
  unfold contractedLaw contribLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext c
  simp only [Function.comp]
  ring

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem density_nonneg (μ : Measure ℝ) (z : ℝ) : 0 ≤ density μ z := by
  unfold density
  exact ((cdf μ).mono.monotoneOn _).derivWithin_nonneg

theorem virtualValue_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    virtualValue μ z ≤ z := by
  unfold virtualValue
  have h1 : 0 ≤ 1 - cdf μ z := sub_nonneg.2 (cdf_le_one μ z)
  have := div_nonneg h1 (density_nonneg μ z)
  linarith

theorem support_subset_Iic (μ : Measure ℝ) {r : ℝ} (hr : μ (Ioi r) = 0) :
    μ.support ⊆ Iic r := by
  apply Measure.support_subset_of_isClosed isClosed_Iic
  rw [mem_ae_iff, compl_Iic]; exact hr

theorem measure_Ioi_eq_zero_of_upper (μ : Measure ℝ) {b : ℝ} (hb : ∀ y ∈ μ.support, y ≤ b) :
    μ (Ioi b) = 0 := by
  apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
  intro y hy hys
  exact absurd (hb y hys) (not_le.2 hy)

theorem cdf_eq_one_of_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : ∀ y ∈ μ.support, y ≤ b) : cdf μ b = 1 := by
  rw [cdf_eq_real, Measure.real, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    measure_Ioi_eq_zero_of_upper μ hb]
  simp

/-- The top of the support of a law satisfying Assumption 2.3 and carried by `(-∞, r]`. -/
theorem exists_top (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) :
    ∃ b ∈ μ.support, (∀ y ∈ μ.support, y ≤ b) ∧ cdf μ b = 1 ∧ 0 < b := by
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddAbove μ.support := ⟨r, fun y hy => support_subset_Iic μ hr hy⟩
  set b := sSup μ.support
  have hb : b ∈ μ.support := Measure.isClosed_support.csSup_mem hne hbdd
  have hub : ∀ y ∈ μ.support, y ≤ b := fun y hy => le_csSup hbdd hy
  refine ⟨b, hb, hub, cdf_eq_one_of_upper μ hub, ?_⟩
  have hpos : 0 < μ (Ioi 0) := by
    have h0 := hμ.nondegenerate
    rw [cdf_eq_real, Measure.real] at h0
    have : μ (Iic 0) ≠ 1 := by
      intro h; rw [h] at h0; simp at h0
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    have hle : μ (Iic 0) ≤ 1 := prob_le_one
    exact tsub_pos_of_lt (lt_of_le_of_ne hle this)
  obtain ⟨y, hy0, hys⟩ := Measure.nonempty_inter_support_of_pos hpos
  exact lt_of_lt_of_le hy0 (hub y hys)

theorem top_mem_vvDomain (μ : Measure ℝ) {b : ℝ} (hb : b ∈ μ.support) (hb1 : cdf μ b = 1) :
    b ∈ vvDomain μ := ⟨hb, Or.inl hb1⟩

theorem virtualValue_top (μ : Measure ℝ) {b : ℝ} (hb1 : cdf μ b = 1) :
    virtualValue μ b = b := by
  simp [virtualValue, hb1]

/-- Below the top of the support, the CDF is `< 1`. -/
theorem cdf_lt_one_of_lt_top (μ : Measure ℝ) [IsProbabilityMeasure μ] {b y : ℝ}
    (hb : b ∈ μ.support) (hyb : y < b) : cdf μ y < 1 := by
  have hpos : 0 < μ (Ioi y) :=
    (Measure.mem_support_iff_forall b).1 hb _ (Ioi_mem_nhds hyb)
  rw [cdf_eq_real, Measure.real, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  have hne : μ (Ioi y) ≠ ⊤ := measure_ne_top _ _
  have h1 : (1 - μ (Ioi y)) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have h2 : (1 - μ (Ioi y)).toReal < (1 : ENNReal).toReal :=
    (ENNReal.toReal_lt_toReal (by simp) ENNReal.one_ne_top).2 h1
  simpa using h2

/-- No atom strictly below the top of the support. -/
theorem measure_singleton_of_lt_top (μ : Measure ℝ) (hμ : Assumption23 μ) {b y : ℝ}
    (hb : b ∈ μ.support) (hyb : y < b) : μ {y} = 0 := by
  by_contra h
  exact absurd (hμ.atom_right y h b hb) (not_le.2 hyb)

/-- Almost every point is in `vvDomain`. -/
theorem ae_vvDomain (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) : μ (vvDomain μ)ᶜ = 0 := by
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hr
  -- complement ⊆ supportᶜ ∪ (support \ vvDomain), the latter has at most one point z0
  by_cases hex : ∃ z0 ∈ μ.support, z0 ∉ vvDomain μ
  · obtain ⟨z0, hz0, hz0v⟩ := hex
    have hsub : (vvDomain μ)ᶜ ⊆ μ.supportᶜ ∪ {z0} := by
      intro z hz
      by_cases hzs : z ∈ μ.support
      · right
        have h1 := hμ.regular.2 z hzs hz z0 hz0
        have h2 := hμ.regular.2 z0 hz0 hz0v z hzs
        simp [le_antisymm h1 h2]
      · left; exact hzs
    apply measure_mono_null hsub
    rw [measure_union_null_iff]
    refine ⟨Measure.measure_compl_support, ?_⟩
    by_contra h
    -- an atom at z0: then z0 is the top, cdf = 1, contradiction
    have hz0top : ∀ y ∈ μ.support, y ≤ z0 := hμ.atom_right z0 h
    exact hz0v ⟨hz0, Or.inl (cdf_eq_one_of_upper μ hz0top)⟩
  · push_neg at hex
    apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
    intro z hz hzs
    exact hz (hex z hzs)

/-- An interior point of the support below the top has positive density. -/
theorem mem_interior_support (μ : Measure ℝ) (hμ : Assumption23 μ) {y1 y y2 : ℝ}
    (h1 : y1 ∈ μ.support) (h2 : y2 ∈ μ.support) (hy1 : y1 < y) (hy2 : y < y2) :
    y ∈ interior μ.support := by
  have hIcc : Icc y1 y2 ⊆ μ.support := hμ.support_ordConnected.out h1 h2
  exact interior_mono hIcc (by rw [interior_Icc]; exact ⟨hy1, hy2⟩)

theorem density_pos_of_between (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    {y1 y b : ℝ} (h1 : y1 ∈ μ.support) (hb : b ∈ μ.support) (hy : y ∈ μ.support)
    (hy1 : y1 < y) (hyb : y < b) : 0 < density μ y := by
  rcases (density_nonneg μ y).lt_or_eq with h | h
  · exact h
  · exfalso
    have hnot : y ∉ vvDomain μ := by
      rintro ⟨_, hc | hd⟩
      · exact absurd hc (cdf_lt_one_of_lt_top μ hb hyb).ne
      · linarith
    exact absurd (hμ.regular.2 y hy hnot y1 h1) (not_le.2 hy1)

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem survival_eq_of_no_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] {y : ℝ}
    (hy : μ {y} = 0) : survival μ y = 1 - cdf μ y := by
  unfold survival
  rw [cdf_eq_real, Measure.real]
  have h1 : μ (Ici y) = μ (Ioi y) := by
    rw [← Ioi_union_left, measure_union (by simp) (measurableSet_singleton y), hy, add_zero]
  rw [h1, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

/-- `y ↦ Pr[v ≥ y]` is left-continuous. -/
theorem tendsto_survival_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    Tendsto (survival μ) (𝓝[<] y) (𝓝 (survival μ y)) := by
  have h1 := tendsto_measure_biInter_gt (μ := μ) (s := fun u => Ici (-u)) (a := -y)
    (fun u _ => measurableSet_Ici.nullMeasurableSet)
    (fun i j _ hij => Ici_subset_Ici.2 (by linarith))
    ⟨-y + 1, by linarith, measure_ne_top _ _⟩
  have hI : ⋂ u > -y, Ici (-u) = Ici y := by
    ext z
    simp only [mem_iInter, mem_Ici, gt_iff_lt]
    constructor
    · intro h
      by_contra hz
      push Not at hz
      have := h (-((z + y) / 2)) (by linarith)
      linarith
    · intro hz u hu; linarith
  rw [hI] at h1
  have h2 := h1.comp (tendsto_neg_nhdsLT (a := y))
  have h3 : Tendsto (fun y' => μ (Ici y')) (𝓝[<] y) (𝓝 (μ (Ici y))) := by
    refine h2.congr fun y' => ?_
    simp
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3

theorem cdf_continuousAt_interior (μ : Measure ℝ) (hμ : Assumption23 μ) {y : ℝ}
    (hy : y ∈ interior μ.support) : ContinuousAt (cdf μ) y := by
  rw [continuousAt_iff_continuous_left_right]
  obtain ⟨⟨d, hd⟩, _⟩ := hμ.differentiable y hy
  exact ⟨hd.continuousWithinAt, (cdf μ).right_continuous y⟩

/-- Right derivative of `R̃(y) = (y - x)(1 - F(y))` at interior points. -/
theorem hasDerivWithinAt_rev (μ : Measure ℝ) (hμ : Assumption23 μ) (x : ℝ) {y : ℝ}
    (hy : y ∈ interior μ.support) :
    HasDerivWithinAt (fun y => (y - x) * (1 - cdf μ y))
      ((1 - cdf μ y) - (y - x) * density μ y) (Ici y) y := by
  have hF := (hμ.differentiable y hy).2
  have h1 : HasDerivWithinAt (fun y => y - x) 1 (Ici y) y := (hasDerivWithinAt_id y _).sub_const x
  have h2 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y := hF.const_sub 1
  have := h1.mul h2
  refine this.congr_deriv ?_
  ring

/-- Claim C: if `z ∈ vvDomain μ` and `x = ϕ(z)`, then `z` maximizes `y ↦ (y − x)·Pr[v ≥ y]` over the
support. -/
theorem revenue_shift_max (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    {r : ℝ} (hr : μ (Ioi r) = 0) {z : ℝ} (hz : z ∈ vvDomain μ) {y : ℝ} (hy : y ∈ μ.support) :
    (y - virtualValue μ z) * survival μ y ≤ (z - virtualValue μ z) * survival μ z := by
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hr
  set x := virtualValue μ z with hxdef
  obtain ⟨hzs, hzdom⟩ := hz
  by_cases hz1 : cdf μ z = 1
  · -- z is the top
    have hx : x = z := by rw [hxdef, virtualValue_top μ hz1]
    have hyz : y ≤ z := by
      by_contra hwz
      push Not at hwz
      exact absurd hz1 (cdf_lt_one_of_lt_top μ hy hwz).ne
    rw [hx, sub_self, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg
  · have hzd : 0 < density μ z := hzdom.resolve_left hz1
    have hzb : z < b := lt_of_le_of_ne (hub z hzs) (fun h => hz1 (h ▸ hb1))
    have hzv : z ∈ vvDomain μ := ⟨hzs, Or.inr hzd⟩
    set R : ℝ → ℝ := fun t => (t - x) * (1 - cdf μ t) with hR
    set D : ℝ → ℝ := fun t => (1 - cdf μ t) - (t - x) * density μ t with hD
    -- interior points between a support point and the top
    have hint : ∀ {y1 t : ℝ}, y1 ∈ μ.support → y1 < t → t < b →
        t ∈ interior μ.support ∧ t ∈ vvDomain μ ∧ 0 < density μ t := by
      intro y1 t h1 h1t htb
      have hti := mem_interior_support μ hμ h1 hb h1t htb
      have hts : t ∈ μ.support := interior_subset hti
      have hd := density_pos_of_between μ hμ h1 hb hts h1t htb
      exact ⟨hti, ⟨hts, Or.inr hd⟩, hd⟩
    have hDsign : ∀ t, 0 < density μ t → D t = density μ t * (x - virtualValue μ t) := by
      intro t ht
      simp only [hD, virtualValue]
      field_simp
      ring
    have hRcont : ∀ {y1 t : ℝ}, y1 ∈ μ.support → y1 < t → t < b → ContinuousAt R t := by
      intro y1 t h1 h1t htb
      have hc := cdf_continuousAt_interior μ hμ (hint h1 h1t htb).1
      exact (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.sub hc)
    have hRright : ∀ t, Tendsto R (𝓝[>] t) (𝓝 (R t)) := by
      intro t
      have hc : ContinuousWithinAt (cdf μ) (Ioi t) t :=
        ((cdf μ).right_continuous t).mono Ioi_subset_Ici_self
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul
        (continuousWithinAt_const.sub hc)).tendsto
    have hmono := hμ.regular.1
    -- decreasing after z
    have hdec : ∀ y' ∈ Ioo z b, R y' ≤ R z := by
      rintro y' ⟨hzy', hy'b⟩
      have key : ∀ c ∈ Ioo z y', R y' ≤ R c := by
        rintro c ⟨hzc, hcy'⟩
        have hcont : ContinuousOn R (Icc c y') := fun t ht =>
          (hRcont hzs (lt_of_lt_of_le hzc ht.1) (lt_of_le_of_lt ht.2 hy'b)).continuousWithinAt
        have := image_le_of_deriv_right_le_deriv_boundary (f := R) (f' := D) (a := c) (b := y')
          (B := fun _ => R c) (B' := fun _ => 0) hcont
          (fun t ht => hasDerivWithinAt_rev μ hμ x
            (hint hzs (lt_of_lt_of_le hzc ht.1) (lt_trans ht.2 hy'b)).1)
          le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
          (fun t ht => by
            obtain ⟨_, htv, htd⟩ := hint hzs (lt_of_lt_of_le hzc ht.1) (lt_trans ht.2 hy'b)
            rw [hDsign t htd]
            have : x ≤ virtualValue μ t := hmono hzv htv (by linarith [ht.1])
            exact mul_nonpos_of_nonneg_of_nonpos htd.le (by linarith))
          (right_mem_Icc.2 hcy'.le)
        exact this
      apply ge_of_tendsto (hRright z)
      filter_upwards [Ioo_mem_nhdsGT hzy'] with c hc
      exact key c hc
    -- increasing before z
    have hinc : ∀ y ∈ μ.support, y < z → R y ≤ R z := by
      intro y hys hyz
      have key1 : ∀ y' ∈ Ioo y z, R y' ≤ R z := by
        rintro y' ⟨hyy', hy'z⟩
        have key : ∀ c ∈ Ioo y' z, R y' ≤ R c := by
          rintro c ⟨hy'c, hcz⟩
          have hcont : ContinuousOn (fun t => -R t) (Icc y' c) := fun t ht =>
            (hRcont hys (lt_of_lt_of_le hyy' ht.1)
              (by linarith [ht.2])).neg.continuousWithinAt
          have := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -R t)
            (f' := fun t => -D t) (a := y') (b := c)
            (B := fun _ => -R y') (B' := fun _ => 0) hcont
            (fun t ht => (hasDerivWithinAt_rev μ hμ x
              (hint hys (lt_of_lt_of_le hyy' ht.1) (by linarith [ht.2])).1).neg)
            le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
            (fun t ht => by
              obtain ⟨_, htv, htd⟩ := hint hys (lt_of_lt_of_le hyy' ht.1) (by linarith [ht.2])
              rw [hDsign t htd]
              have : virtualValue μ t ≤ x := hmono htv hzv (by linarith [ht.2])
              have := mul_nonneg htd.le (sub_nonneg.2 this)
              linarith)
            (right_mem_Icc.2 hy'c.le)
          linarith
        have hcz : Tendsto R (𝓝[<] z) (𝓝 (R z)) :=
          (hRcont hys hyz hzb).tendsto.mono_left nhdsWithin_le_nhds
        apply ge_of_tendsto hcz
        filter_upwards [Ioo_mem_nhdsLT hy'z] with c hc
        exact key c hc
      apply le_of_tendsto (hRright y)
      filter_upwards [Ioo_mem_nhdsGT hyz] with c hc
      exact key1 c hc
    have hsurv : ∀ t ∈ μ.support, t < b → survival μ t = 1 - cdf μ t := fun t _ htb =>
      survival_eq_of_no_atom μ (measure_singleton_of_lt_top μ hμ hb htb)
    rw [hsurv z hzs hzb]
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · rw [hsurv y hy (lt_trans hyz hzb)]; exact hinc y hy hyz
    · rw [hsurv y hy hzb]
    · rcases (hub y hy).lt_or_eq with hyb | hyb
      · rw [hsurv y hy hyb]; exact hdec y ⟨hzy, hyb⟩
      · -- y = b: left limit
        subst hyb
        have ht : Tendsto (fun t => (t - x) * survival μ t) (𝓝[<] y) (𝓝 ((y - x) * survival μ y)) :=
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).mul
            (tendsto_survival_left μ y)
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hzy] with c hc
        rw [hsurv c (by
          rcases hμ.support_ordConnected.out hzs hy ⟨hc.1.le, hc.2.le⟩ with h
          exact h) hc.2]
        exact hdec c hc

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

/-- Mean value inequality from right derivatives on the open interval. -/
theorem rd_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivWithinAt f (f' y) (Ici y) y) (hC : ∀ y ∈ Ioo a b, f' y ≤ C) :
    f b - f a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have key : ∀ a' ∈ Ioo a b, f b ≤ f a' + C * (b - a') := by
    intro a' ha'
    have hB : ∀ y, HasDerivWithinAt (fun y => f a' + C * (y - a')) C (Ici y) y := fun y =>
      ((((hasDerivWithinAt_id y (Ici y)).sub_const a').const_mul C).const_add (f a')).congr_deriv
        (by simp)
    have := image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := a') (b := b)
      (hc.mono (Icc_subset_Icc ha'.1.le le_rfl))
      (fun y hy => hd y ⟨ha'.1.trans_le hy.1, hy.2⟩)
      (B := fun y => f a' + C * (y - a')) (B' := fun _ => C) (by simp)
      (by fun_prop) (fun y _ => hB y)
      (fun y hy => hC y ⟨ha'.1.trans_le hy.1, hy.2⟩)
    exact this ⟨ha'.2.le, le_rfl⟩
  have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    have := (hc a ⟨le_rfl, hab⟩).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT h] at this
  have h2 : Tendsto (fun a' => C * (b - a')) (𝓝[>] a) (𝓝 (C * (b - a))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto (h1.add h2) (eventually_of_mem (Ioo_mem_nhdsGT h) key)
  linarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- On `[x, b)` (no atoms there) the survival function is `1 − F`. -/
theorem survival_eq_below_top (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support) (hyb : y < b) :
    survival μ y = 1 - cdf μ y :=
  survival_eq_of_no_atom μ (measure_singleton_of_lt_top μ hμ hb hyb)

/-- Exponential lower bound on the survival function from an upper bound `K` on the hazard rate,
in the case where some point of the support lies at or below `x`. -/
theorem survival_ge_of_hazard_aux (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z K : ℝ} (hx : ∃ y1 ∈ μ.support, y1 ≤ x) (hxz : x ≤ z) (hzb : z ≤ b)
    (hh : ∀ y ∈ Ioo x z, hazardRate μ y ≤ K) :
    survival μ x * Real.exp (-(K * (z - x))) ≤ survival μ z := by
  obtain ⟨y1, hy1, hy1x⟩ := hx
  rcases hxz.eq_or_lt with hxz' | hxz'
  · subst hxz'; simp
  have hint : ∀ y ∈ Ioo x z, y ∈ interior μ.support := fun y hy =>
    mem_interior_support μ hμ hy1 hb (hy1x.trans_lt hy.1) (hy.2.trans_le hzb)
  set Φ := fun y => -(survival μ y * Real.exp (K * (y - x))) with hΦ
  -- continuity
  have hcS : ContinuousOn (survival μ) (Icc x z) := by
    intro y hy
    rcases hy.2.lt_or_eq with hyz | hyz
    · have hEq : survival μ =ᶠ[𝓝[Icc x z] y] fun y => 1 - cdf μ y := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyz)] with y' hy'
        exact survival_eq_below_top μ hμ hb (lt_of_lt_of_le hy' hzb)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq
        (survival_eq_below_top μ hμ hb (hyz.trans_le hzb))
      refine continuousWithinAt_const.sub ?_
      rcases hy.1.lt_or_eq with hxy | hxy
      · exact (cdf_continuousAt_interior μ hμ (hint y ⟨hxy, hyz⟩)).continuousWithinAt
      · subst hxy
        exact ((cdf μ).right_continuous _).mono fun u hu => hu.1
    · subst hyz
      have : ContinuousWithinAt (survival μ) (Iio y) y := tendsto_survival_left μ y
      rw [continuousWithinAt_Iio_iff_Iic] at this
      exact this.mono fun u hu => hu.2
  have hcΦ : ContinuousOn Φ (Icc x z) :=
    (hcS.mul ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn)).neg
  -- right derivative
  have hd : ∀ y ∈ Ioo x z, HasDerivWithinAt Φ
      (-((-density μ y) * Real.exp (K * (y - x)) +
        survival μ y * (Real.exp (K * (y - x)) * K))) (Ici y) y := by
    intro y hy
    have hyb : y < b := hy.2.trans_le hzb
    have hF := (hμ.differentiable y (hint y hy)).2
    have hS : HasDerivWithinAt (survival μ) (-density μ y) (Ici y) y := by
      have h0 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y :=
        hF.const_sub 1
      refine h0.congr_of_eventuallyEq ?_ (survival_eq_below_top μ hμ hb hyb)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyb)] with y' hy'
      exact survival_eq_below_top μ hμ hb hy'
    have hE : HasDerivWithinAt (fun y => Real.exp (K * (y - x))) (Real.exp (K * (y - x)) * K)
        (Ici y) y := by
      have := (((hasDerivAt_id y).sub_const x).const_mul K).exp
      simpa using this.hasDerivWithinAt
    exact (hS.mul hE).neg
  have hbound : ∀ y ∈ Ioo x z, -((-density μ y) * Real.exp (K * (y - x)) +
        survival μ y * (Real.exp (K * (y - x)) * K)) ≤ 0 := by
    intro y hy
    have hyb : y < b := hy.2.trans_le hzb
    have hcdf := cdf_lt_one_of_lt_top μ hb hyb
    have hpos : 0 < 1 - cdf μ y := by linarith
    have hhz := hh y hy
    rw [hazardRate, div_le_iff₀ hpos] at hhz
    rw [survival_eq_below_top μ hμ hb hyb]
    have he := Real.exp_pos (K * (y - x))
    nlinarith
  have := rd_le hxz'.le hcΦ hd hbound
  simp only [hΦ, sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul] at this
  have hexp : Real.exp (K * (z - x)) * Real.exp (-(K * (z - x))) = 1 := by
    rw [← Real.exp_add]; simp
  have hS0 : 0 ≤ survival μ z := ENNReal.toReal_nonneg
  have h2 : survival μ x ≤ survival μ z * Real.exp (K * (z - x)) := by linarith
  calc survival μ x * Real.exp (-(K * (z - x)))
      ≤ survival μ z * Real.exp (K * (z - x)) * Real.exp (-(K * (z - x))) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = survival μ z := by rw [mul_assoc, hexp, mul_one]

theorem survival_antitone : Antitone (survival μ) := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.2 h))

theorem survival_le_one (y : ℝ) : survival μ y ≤ 1 := by
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Exponential lower bound on the survival function from a hazard-rate bound. -/
theorem survival_ge_of_hazard (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z K : ℝ} (hK : 0 ≤ K) (hxz : x ≤ z) (hzb : z ≤ b)
    (hh : ∀ y ∈ Ioo x z, y ∈ μ.support → hazardRate μ y ≤ K) :
    survival μ x * Real.exp (-(K * (z - x))) ≤ survival μ z := by
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ x
  · obtain ⟨y1, hy1, hy1x⟩ := hx
    refine survival_ge_of_hazard_aux μ hμ hb ⟨y1, hy1, hy1x⟩ hxz hzb fun y hy => hh y hy ?_
    exact hμ.support_ordConnected.out hy1 hb ⟨hy1x.trans hy.1.le, (hy.2.trans_le hzb).le⟩
  push Not at hx
  -- every support point is `> x`; let `a0` be the bottom of the support
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨x, fun y hy => (hx y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hxa0 : x ≤ a0 := le_csInf hne fun y hy => (hx y hy).le
  have hSa0 : survival μ a0 = 1 := by
    unfold survival
    have hc : μ (Iio a0) = 0 := by
      apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
      intro y hy hys
      exact absurd (csInf_le hbdd hys) (not_le.2 hy)
    have : μ (Ici a0) = 1 := by
      rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hc, tsub_zero]
    simp [this]
  have hSx : survival μ x = 1 := by
    have h1 := survival_antitone μ hxa0
    have h2 := survival_le_one μ x
    linarith
  rcases le_or_gt z a0 with hza | hza
  · have h1 : survival μ z = 1 := by
      have := survival_antitone μ hza
      have h2 := survival_le_one μ z
      linarith
    rw [h1, hSx, one_mul]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ K * (z - x) := mul_nonneg hK (by linarith)
    linarith
  · have h := survival_ge_of_hazard_aux μ hμ hb (x := a0) (z := z) (K := K) ⟨a0, ha0, le_rfl⟩
      hza.le hzb fun y hy => hh y ⟨hxa0.trans_lt hy.1, hy.2⟩
        (hμ.support_ordConnected.out ha0 hb ⟨hy.1.le, (hy.2.trans_le hzb).le⟩)
    rw [hSa0, one_mul] at h
    rw [hSx, one_mul]
    refine le_trans (Real.exp_le_exp.2 ?_) h
    have : K * (z - a0) ≤ K * (z - x) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith

/-- Below the smallest point `z` with virtual value `≥ x`, the hazard rate is at most
`1/(z − x)` (MHR). -/
theorem hazard_le_of_min (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z y : ℝ} (hxy : x < y) (hyz : y < z) (hzb : z ≤ b) (hy : y ∈ μ.support)
    (hmin : ∀ y' ∈ vvDomain μ, x ≤ virtualValue μ y' → z ≤ y') :
    hazardRate μ y ≤ 1 / (z - x) := by
  by_contra H
  push Not at H
  have hzx : 0 < z - x := by linarith
  have hpos : 0 < hazardRate μ y := lt_trans (by positivity) H
  set c := x + 1 / hazardRate μ y
  have hc : c < z := by
    have : 1 / hazardRate μ y < z - x := by
      rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hzx] at H; linarith
    simp only [c]; linarith
  set y' := (max y c + z) / 2
  have hy'1 : y < y' := by have := le_max_left y c; simp only [y']; linarith
  have hy'2 : y' < z := by have := max_lt hyz hc; simp only [y']; linarith
  have hy'c : c < y' := by have := le_max_right y c; simp only [y']; linarith
  have hy'b : y' < b := hy'2.trans_le hzb
  have hy's : y' ∈ μ.support := hμ.support_ordConnected.out hy hb ⟨hy'1.le, hy'b.le⟩
  have hd : 0 < density μ y' := density_pos_of_between μ hμ hy hb hy's hy'1 hy'b
  have hvv : y' ∈ vvDomain μ := ⟨hy's, Or.inr hd⟩
  have hϕ : virtualValue μ y' < x := by
    by_contra h'; push Not at h'
    exact absurd (hmin y' hvv h') (not_le.2 hy'2)
  have hmono : hazardRate μ y ≤ hazardRate μ y' :=
    hmhr ⟨hy, cdf_lt_one_of_lt_top μ hb (hyz.trans_le hzb)⟩
      ⟨hy's, cdf_lt_one_of_lt_top μ hb hy'b⟩ hy'1.le
  have h1 : (1 - cdf μ y') / density μ y' ≤ 1 / hazardRate μ y := by
    have : (1 - cdf μ y') / density μ y' = 1 / hazardRate μ y' := by
      simp [hazardRate]
    rw [this]
    exact one_div_le_one_div_of_le hpos hmono
  simp only [virtualValue] at hϕ
  simp only [c] at hy'c
  linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem survival_continuousOn (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z : ℝ} (hx : ∃ y1 ∈ μ.support, y1 ≤ x) (hzb : z ≤ b) :
    ContinuousOn (survival μ) (Icc x z) := by
  obtain ⟨y1, hy1, hy1x⟩ := hx
  intro y hy
  rcases hy.2.lt_or_eq with hyz | hyz
  · have hEq : survival μ =ᶠ[𝓝[Icc x z] y] fun y => 1 - cdf μ y := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyz)] with y' hy'
      exact survival_eq_below_top μ hμ hb (lt_of_lt_of_le hy' hzb)
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq
      (survival_eq_below_top μ hμ hb (hyz.trans_le hzb))
    refine continuousWithinAt_const.sub ?_
    rcases hy.1.lt_or_eq with hxy | hxy
    · exact (cdf_continuousAt_interior μ hμ (mem_interior_support μ hμ hy1 hb
        (hy1x.trans_lt hxy) (hyz.trans_le hzb))).continuousWithinAt
    · subst hxy
      exact ((cdf μ).right_continuous _).mono fun u hu => hu.1
  · subst hyz
    have : ContinuousWithinAt (survival μ) (Iio y) y := tendsto_survival_left μ y
    rw [continuousWithinAt_Iio_iff_Iic] at this
    exact this.mono fun u hu => hu.2

theorem hasDerivWithinAt_survival (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support)
    (hy : y ∈ interior μ.support) (hyb : y < b) :
    HasDerivWithinAt (survival μ) (-density μ y) (Ici y) y := by
  have hF := (hμ.differentiable y hy).2
  have h0 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y := hF.const_sub 1
  refine h0.congr_of_eventuallyEq ?_ (survival_eq_below_top μ hμ hb hyb)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyb)] with y' hy'
  exact survival_eq_below_top μ hμ hb hy'

theorem hazardRate_nonneg (y : ℝ) : 0 ≤ hazardRate μ y := by
  unfold hazardRate
  apply div_nonneg (density_nonneg μ y)
  have : cdf μ y ≤ 1 := cdf_le_one μ y
  linarith

theorem survival_pos_of_lt_top {b y : ℝ} (hb : b ∈ μ.support) (hyb : y < b) :
    0 < survival μ y := by
  unfold survival
  have hpos : 0 < μ (Ioi y) := (Measure.mem_support_iff_forall b).1 hb _ (Ioi_mem_nhds hyb)
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono Ioi_subset_Ici_self)).ne'
    (measure_ne_top _ _)

/-- Right derivative of `L = −log S` at interior points below the top. -/
theorem hasDerivWithinAt_negLogSurv (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support)
    (hy : y ∈ interior μ.support) (hyb : y < b) :
    HasDerivWithinAt (fun t => -Real.log (survival μ t)) (hazardRate μ y) (Ici y) y := by
  have hS := hasDerivWithinAt_survival μ hμ hb hy hyb
  have hpos := survival_pos_of_lt_top μ hb hyb
  have := (hS.log hpos.ne').neg
  refine this.congr_deriv ?_
  rw [survival_eq_below_top μ hμ hb hyb, hazardRate]
  ring

/-- Bottom of the support: below it the survival function is `1`. -/
theorem survival_eq_one_below {y : ℝ} (hy : ∀ y1 ∈ μ.support, y ≤ y1) : survival μ y = 1 := by
  unfold survival
  have hc : μ (Iio y) = 0 := by
    apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
    intro u hu hus
    exact absurd (hy u hus) (not_le.2 hu)
  have : μ (Ici y) = 1 := by
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hc, tsub_zero]
  simp [this]

theorem density_eq_zero_below {u : ℝ} (hu : ∀ y1 ∈ μ.support, u < y1) : density μ u = 0 := by
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨u, fun y hy => (hu y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hua : u < a0 := hu a0 ha0
  have hzero : ∀ t < a0, cdf μ t = 0 := by
    intro t ht
    rw [cdf_eq_real, Measure.real]
    have : μ (Iic t) = 0 := by
      apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
      intro s hs hss
      exact absurd (csInf_le hbdd hss) (not_le.2 (lt_of_le_of_lt hs ht))
    simp [this]
  have hd : HasDerivWithinAt (cdf μ) 0 (Ici u) u := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici u) u := hasDerivWithinAt_const _ _ _
    refine h0.congr_of_eventuallyEq ?_ (hzero u hua)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hua)] with t ht
    exact hzero t ht
  exact hd.derivWithin (uniqueDiffWithinAt_Ici u)

/-- (G1) supporting-line inequality from the left endpoint. -/
theorem negLogSurv_G1 (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {u v : ℝ} (huv : u ≤ v) (hub : u < b) (hvb : v ≤ b) (hSv : 0 < survival μ v) :
    hazardRate μ u * (v - u) ≤ -Real.log (survival μ v) - -Real.log (survival μ u) := by
  have hSu : survival μ v ≤ survival μ u := survival_antitone μ huv
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ u
  · obtain ⟨y1, hy1, hy1u⟩ := hx
    have hus : u ∈ μ.support := hμ.support_ordConnected.out hy1 hb ⟨hy1u, hub.le⟩
    have hint : ∀ t ∈ Ioo u v, t ∈ interior μ.support := fun t ht =>
      mem_interior_support μ hμ hy1 hb (hy1u.trans_lt ht.1) (ht.2.trans_le hvb)
    have hcS := survival_continuousOn μ hμ hb ⟨y1, hy1, hy1u⟩ hvb
    have hpos : ∀ t ∈ Icc u v, survival μ t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le hSv (survival_antitone μ ht.2)).ne'
    have hcL : ContinuousOn (fun t => hazardRate μ u * t - -Real.log (survival μ t)) (Icc u v) :=
      (continuousOn_const.mul continuousOn_id).sub (hcS.log hpos).neg
    have hd : ∀ t ∈ Ioo u v, HasDerivWithinAt
        (fun t => hazardRate μ u * t - -Real.log (survival μ t))
        (hazardRate μ u * 1 - hazardRate μ t) (Ici t) t := fun t ht =>
      ((hasDerivWithinAt_id t _).const_mul _).sub
        (hasDerivWithinAt_negLogSurv μ hμ hb (hint t ht) (ht.2.trans_le hvb))
    have hbd : ∀ t ∈ Ioo u v, hazardRate μ u * 1 - hazardRate μ t ≤ 0 := by
      intro t ht
      have htb : t < b := ht.2.trans_le hvb
      have hts : t ∈ μ.support := interior_subset (hint t ht)
      have := hmhr ⟨hus, cdf_lt_one_of_lt_top μ hb hub⟩ ⟨hts, cdf_lt_one_of_lt_top μ hb htb⟩
        ht.1.le
      linarith
    have := rd_le huv hcL hd hbd
    simp only [zero_mul] at this
    linarith
  · push Not at hx
    have hd0 := density_eq_zero_below μ hx
    have : hazardRate μ u = 0 := by simp [hazardRate, hd0]
    rw [this, zero_mul]
    have := Real.log_le_log hSv hSu
    linarith

/-- (G2) supporting-line inequality from the right endpoint. -/
theorem negLogSurv_G2 (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {u v : ℝ} (huv : u ≤ v) (hvb : v < b) :
    -Real.log (survival μ v) - -Real.log (survival μ u) ≤ hazardRate μ v * (v - u) := by
  have hSv := survival_pos_of_lt_top μ hb hvb
  have hhv := hazardRate_nonneg μ v
  -- the case where a support point lies below `u`
  have main : ∀ u', u' ≤ v → (∃ y1 ∈ μ.support, y1 ≤ u') →
      -Real.log (survival μ v) - -Real.log (survival μ u') ≤ hazardRate μ v * (v - u') := by
    intro u' huv' hx
    obtain ⟨y1, hy1, hy1u⟩ := hx
    have hvs : v ∈ μ.support := hμ.support_ordConnected.out hy1 hb ⟨hy1u.trans huv', hvb.le⟩
    have hint : ∀ t ∈ Ioo u' v, t ∈ interior μ.support := fun t ht =>
      mem_interior_support μ hμ hy1 hb (hy1u.trans_lt ht.1) (ht.2.trans hvb)
    have hcS := survival_continuousOn μ hμ hb ⟨y1, hy1, hy1u⟩ hvb.le
    have hpos : ∀ t ∈ Icc u' v, survival μ t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le hSv (survival_antitone μ ht.2)).ne'
    have hcL : ContinuousOn (fun t => -Real.log (survival μ t) - hazardRate μ v * t) (Icc u' v) :=
      (hcS.log hpos).neg.sub (continuousOn_const.mul continuousOn_id)
    have hd : ∀ t ∈ Ioo u' v, HasDerivWithinAt
        (fun t => -Real.log (survival μ t) - hazardRate μ v * t)
        (hazardRate μ t - hazardRate μ v * 1) (Ici t) t := fun t ht =>
      (hasDerivWithinAt_negLogSurv μ hμ hb (hint t ht) (ht.2.trans hvb)).sub
        ((hasDerivWithinAt_id t _).const_mul _)
    have hbd : ∀ t ∈ Ioo u' v, hazardRate μ t - hazardRate μ v * 1 ≤ 0 := by
      intro t ht
      have hts : t ∈ μ.support := interior_subset (hint t ht)
      have := hmhr ⟨hts, cdf_lt_one_of_lt_top μ hb (ht.2.trans hvb)⟩
        ⟨hvs, cdf_lt_one_of_lt_top μ hb hvb⟩ ht.2.le
      linarith
    have := rd_le huv' hcL hd hbd
    simp only [zero_mul] at this
    linarith
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ u
  · exact main u huv hx
  push Not at hx
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨u, fun y hy => (hx y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hua : u < a0 := hx a0 ha0
  have hSu : survival μ u = 1 := survival_eq_one_below μ fun y hy => (hx y hy).le
  have hSa : survival μ a0 = 1 := survival_eq_one_below μ fun y hy => csInf_le hbdd hy
  rcases lt_or_ge v a0 with hva | hva
  · have hSv1 : survival μ v = 1 := survival_eq_one_below μ fun y hy =>
      (hva.trans_le (csInf_le hbdd hy)).le
    rw [hSv1, hSu]; simp only [Real.log_one, neg_zero, sub_self]
    exact mul_nonneg hhv (by linarith)
  · have h := main a0 hva ⟨a0, ha0, le_rfl⟩
    rw [hSa] at h; rw [hSu]
    have : hazardRate μ v * (v - a0) ≤ hazardRate μ v * (v - u) :=
      mul_le_mul_of_nonneg_left (by linarith) hhv
    linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem measure_Ioc_cdf (s u : ℝ) : μ (Ioc s u) = ENNReal.ofReal (cdf μ u - cdf μ s) := by
  rw [← (cdf μ).measure_Ioc, measure_cdf]

theorem cdf_continuousOn (hμ : Assumption23 μ) {b p t : ℝ} (hb : b ∈ μ.support)
    (hp : p ∈ μ.support) (htb : t < b) : ContinuousOn (cdf μ) (Icc p t) := by
  intro y hy
  rcases hy.1.lt_or_eq with hpy | hpy
  · exact (cdf_continuousAt_interior μ hμ (mem_interior_support μ hμ hp hb hpy
      (hy.2.trans_lt htb))).continuousWithinAt
  · subst hpy
    exact ((cdf μ).right_continuous _).mono fun u hu => hu.1

theorem hasDerivWithinAt_cdf_Ioi (hμ : Assumption23 μ) {y : ℝ} (hy : y ∈ interior μ.support) :
    HasDerivWithinAt (cdf μ) (density μ y) (Ioi y) y :=
  (hμ.differentiable y hy).2.mono Ioi_subset_Ici_self

/-- On `(p, t]` below the top, `∫ f = F(t) − F(p)`. -/
theorem density_integral (hμ : Assumption23 μ) {b p t : ℝ} (hb : b ∈ μ.support)
    (hp : p ∈ μ.support) (hpt : p ≤ t) (htb : t < b) :
    IntegrableOn (density μ) (Ioc p t) ∧ ∫ x in Ioc p t, density μ x = cdf μ t - cdf μ p := by
  have hcont := cdf_continuousOn μ hμ hb hp htb
  have hderiv : ∀ x ∈ Ioo p t, HasDerivWithinAt (cdf μ) (density μ x) (Ioi x) x := fun x hx =>
    hasDerivWithinAt_cdf_Ioi μ hμ (mem_interior_support μ hμ hp hb hx.1 (hx.2.trans htb))
  have hint := intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hderiv fun x _ => density_nonneg μ x
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_of_le hpt]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hpt hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpt).2 hint)

/-- Below the top, `μ` has density `f` on `(p, t]`. -/
theorem restrict_eq_withDensity (hμ : Assumption23 μ) {b p t : ℝ} (hb : b ∈ μ.support)
    (hp : p ∈ μ.support) (hpt : p ≤ t) (htb : t < b) :
    μ.restrict (Ioc p t) =
      (volume.withDensity fun z => ENNReal.ofReal (density μ z)).restrict (Ioc p t) := by
  refine Measure.ext_of_Ioc _ _ fun a c hac => ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    Ioc_inter_Ioc, withDensity_apply _ measurableSet_Ioc]
  set s := max a p
  set u := min c t
  rcases le_or_gt u s with hus | hsu
  · rw [Ioc_eq_empty (not_lt.2 hus)]; simp
  have hs : s ∈ μ.support := hμ.support_ordConnected.out hp hb
    ⟨le_max_right _ _, (hsu.le.trans (min_le_right _ _)).trans htb.le⟩
  have hub : u < b := (min_le_right _ _).trans_lt htb
  obtain ⟨hint, heq⟩ := density_integral μ hμ hb hs hsu.le hub
  rw [measure_Ioc_cdf, ← heq, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => density_nonneg μ x)]


/-- `f·ϕ = z f − (1 − F)` at interior points below the top. -/
theorem density_mul_vv (hμ : Assumption23 μ) {b y y1 : ℝ} (hb : b ∈ μ.support)
    (hy1 : y1 ∈ μ.support) (h1 : y1 < y) (hyb : y < b) :
    density μ y * virtualValue μ y = y * density μ y - (1 - cdf μ y) := by
  have hys : y ∈ μ.support := hμ.support_ordConnected.out hy1 hb ⟨h1.le, hyb.le⟩
  have hd := density_pos_of_between μ hμ hy1 hb hys h1 hyb
  unfold virtualValue
  field_simp

/-- `∫_{(p,t]} ϕ dμ = p(1 − F(p)) − t(1 − F(t))` below the top. -/
theorem integral_vv_Ioc (hμ : Assumption23 μ) {b p t : ℝ} (hb : b ∈ μ.support)
    (hp : p ∈ μ.support) (hpt : p ≤ t) (htb : t < b) :
    IntegrableOn (virtualValue μ) (Ioc p t) μ ∧
      ∫ x in Ioc p t, virtualValue μ x ∂μ = p * (1 - cdf μ p) - t * (1 - cdf μ t) := by
  obtain ⟨hfint, _⟩ := density_integral μ hμ hb hp hpt htb
  have hrest := restrict_eq_withDensity μ hμ hb hp hpt htb
  set f : ℝ → NNReal := fun z => Real.toNNReal (density μ z) with hf
  have hfm : Measurable f := (measurable_density μ).real_toNNReal
  have hwd : (volume.withDensity fun z => ENNReal.ofReal (density μ z)).restrict (Ioc p t) =
      (volume.restrict (Ioc p t)).withDensity fun z => (f z : ENNReal) := by
    rw [restrict_withDensity measurableSet_Ioc]; rfl
  -- the integrand against Lebesgue measure
  set g := fun z => z * density μ z - (1 - cdf μ z) with hg
  have hcont := cdf_continuousOn μ hμ hb hp htb
  have hgint : IntegrableOn g (Ioc p t) := by
    have h1 : IntegrableOn (fun z => z * density μ z) (Ioc p t) := by
      refine Integrable.mono' (hfint.const_mul (|p| + |t|))
        ((measurable_id.mul (measurable_density μ)).aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun z hz => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg μ z)]
      have : |z| ≤ |p| + |t| := by
        rw [abs_le]
        constructor
        · have := neg_abs_le p; have := abs_nonneg t; linarith [hz.1]
        · have := le_abs_self t; have := abs_nonneg p; linarith [hz.2]
      exact mul_le_mul_of_nonneg_right this (density_nonneg μ z)
    have h2 : IntegrableOn (fun z => 1 - cdf μ z) (Ioc p t) :=
      ((continuousOn_const.sub hcont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact h1.sub h2
  have hfg : ∀ z ∈ Ioc p t, (f z : ℝ) • virtualValue μ z = g z := by
    intro z hz
    simp only [hf, smul_eq_mul, Real.coe_toNNReal _ (density_nonneg μ z), hg]
    exact density_mul_vv μ hμ hb hp hz.1 (hz.2.trans_lt htb)
  have hint_eq : ∫ x in Ioc p t, virtualValue μ x ∂μ = ∫ x in Ioc p t, g x := by
    show ∫ x, virtualValue μ x ∂(μ.restrict (Ioc p t)) = _
    rw [hrest, hwd, integral_withDensity_eq_integral_smul hfm]
    exact setIntegral_congr_fun measurableSet_Ioc hfg
  have hvint : IntegrableOn (virtualValue μ) (Ioc p t) μ := by
    show Integrable (virtualValue μ) (μ.restrict (Ioc p t))
    rw [hrest, hwd, integrable_withDensity_iff_integrable_smul hfm]
    exact hgint.congr_fun (fun z hz => (hfg z hz).symm) measurableSet_Ioc
  refine ⟨hvint, ?_⟩
  rw [hint_eq, ← intervalIntegral.integral_of_le hpt]
  have hderiv : ∀ x ∈ Ioo p t, HasDerivWithinAt (fun y => -(y * (1 - cdf μ y))) (g x) (Ioi x) x := by
    intro x hx
    have hx' : x ∈ interior μ.support := mem_interior_support μ hμ hp hb hx.1 (hx.2.trans htb)
    have := ((hasDerivWithinAt_rev μ hμ 0 hx').mono Ioi_subset_Ici_self).neg
    simp only [sub_zero] at this
    refine this.congr_deriv ?_
    simp only [hg]; ring
  have hc2 : ContinuousOn (fun y => -(y * (1 - cdf μ y))) (Icc p t) :=
    (continuousOn_id.mul (continuousOn_const.sub hcont)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hpt hc2 hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpt).2 hgint)]
  ring


theorem integrableOn_null {f : ℝ → ℝ} {s : Set ℝ} (hs : μ s = 0) : IntegrableOn f s μ := by
  rw [IntegrableOn, Measure.restrict_eq_zero.2 hs]; exact integrable_zero_measure

theorem setIntegral_null {f : ℝ → ℝ} {s : Set ℝ} (hs : μ s = 0) : ∫ x in s, f x ∂μ = 0 := by
  rw [Measure.restrict_eq_zero.2 hs]; exact integral_zero_measure _

/-- The top part: `∫_{[b,∞)} ϕ dμ = b·Pr[w ≥ b]`. -/
theorem integral_vv_top {b : ℝ} (hμb : μ (Ioi b) = 0) (hb1 : cdf μ b = 1) :
    IntegrableOn (virtualValue μ) (Ici b) μ ∧
      ∫ x in Ici b, virtualValue μ x ∂μ = b * survival μ b := by
  have hset : Ici b = {b} ∪ Ioi b := by rw [singleton_union, Ioi_insert]
  have h1 : IntegrableOn (virtualValue μ) {b} μ :=
    (integrableOn_singleton_iff (by simp)).2 (Or.inr (measure_lt_top _ _))
  have h2 : IntegrableOn (virtualValue μ) (Ioi b) μ := integrableOn_null μ hμb
  have hdisj : Disjoint ({b} : Set ℝ) (Ioi b) := by simp
  refine ⟨hset ▸ h1.union h2, ?_⟩
  rw [hset, setIntegral_union hdisj measurableSet_Ioi h1 h2, setIntegral_null μ hμb,
    integral_singleton' (measurable_virtualValue μ).stronglyMeasurable, virtualValue_top μ hb1]
  have : survival μ b = μ.real {b} := by
    unfold survival
    rw [hset, measure_union hdisj measurableSet_Ioi, hμb, add_zero]; rfl
  rw [this, smul_eq_mul, add_zero, mul_comm]

/-- **Revenue identity**: `E[ϕ(w) 1{w ≥ p}] = p·Pr[w ≥ p]` for `p` in the support. -/
theorem revenue_identity (hμ : Assumption23 μ) {r : ℝ} (hμr : μ (Ioi r) = 0) {p : ℝ}
    (hp : p ∈ μ.support) :
    IntegrableOn (virtualValue μ) (Ici p) μ ∧
      ∫ x in Ici p, virtualValue μ x ∂μ = p * survival μ p := by
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hμr
  have hμb : μ (Ioi b) = 0 := measure_Ioi_eq_zero_of_upper μ hub
  obtain ⟨htopi, htop⟩ := integral_vv_top μ hμb hb1
  rcases (hub p hp).lt_or_eq with hpb | hpb
  swap
  · rw [hpb]; exact ⟨htopi, htop⟩
  have hp0 : μ {p} = 0 := measure_singleton_of_lt_top μ hμ hb hpb
  -- decomposition at `t ∈ (p, b)`
  set t0 := (p + b) / 2 with ht0
  have hpt0 : p < t0 := by rw [ht0]; linarith
  have ht0b : t0 < b := by rw [ht0]; linarith
  have ht0s : t0 ∈ μ.support := hμ.support_ordConnected.out hp hb ⟨hpt0.le, ht0b.le⟩
  have ht0v : t0 ∈ vvDomain μ :=
    ⟨ht0s, Or.inr (density_pos_of_between μ hμ hp hb ht0s hpt0 ht0b)⟩
  -- boundedness of `ϕ` on `(t0, b)`
  have hbdd : ∀ y ∈ Ioo t0 b, |virtualValue μ y| ≤ |virtualValue μ t0| + |b| := by
    intro y hy
    have hys : y ∈ μ.support := hμ.support_ordConnected.out ht0s hb ⟨hy.1.le, hy.2.le⟩
    have hyv : y ∈ vvDomain μ :=
      ⟨hys, Or.inr (density_pos_of_between μ hμ ht0s hb hys hy.1 hy.2)⟩
    have h1 := hμ.regular.1 ht0v hyv hy.1.le
    have h2 := virtualValue_le μ y
    rw [abs_le]
    constructor
    · have := neg_abs_le (virtualValue μ t0); have := abs_nonneg b; linarith
    · have := le_abs_self b; have := abs_nonneg (virtualValue μ t0); linarith [hy.2]
  have hIoo : ∀ t, t0 ≤ t → IntegrableOn (virtualValue μ) (Ioo t b) μ := by
    intro t ht
    refine Measure.integrableOn_of_bounded (M := |virtualValue μ t0| + |b|)
      (measure_lt_top _ _).ne (measurable_virtualValue μ).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy => by
      rw [Real.norm_eq_abs]; exact hbdd y ⟨ht.trans_lt hy.1, hy.2⟩
  -- the decomposition identity
  have hdecomp : ∀ t, t0 ≤ t → t < b →
      IntegrableOn (virtualValue μ) (Ici p) μ ∧
      ∫ x in Ici p, virtualValue μ x ∂μ =
        (p * (1 - cdf μ p) - t * (1 - cdf μ t)) + ∫ x in Ioo t b, virtualValue μ x ∂μ +
          b * survival μ b := by
    intro t ht htb
    have hpt : p < t := hpt0.trans_le ht
    obtain ⟨hIoci, hIoc⟩ := integral_vv_Ioc μ hμ hb hp hpt.le htb
    have hset : Ici p = {p} ∪ (Ioc p t ∪ (Ioo t b ∪ Ici b)) := by
      ext y; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioc, mem_Ioo]
      constructor
      · intro hy
        rcases hy.lt_or_eq with h | h
        · rcases le_or_gt y t with h' | h'
          · exact Or.inr (Or.inl ⟨h, h'⟩)
          · rcases lt_or_ge y b with h'' | h''
            · exact Or.inr (Or.inr (Or.inl ⟨h', h''⟩))
            · exact Or.inr (Or.inr (Or.inr h''))
        · exact Or.inl h.symm
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | h)
        · exact h.ge
        · exact h.le
        · linarith
        · linarith
    have hpI : IntegrableOn (virtualValue μ) {p} μ := integrableOn_null μ hp0
    have hA := hIoo t ht
    have hd1 : Disjoint (Ioo t b) (Ici b) := by
      rw [Set.disjoint_left]; intro y hy hy'; exact absurd hy.2 (not_lt.2 hy')
    have hd2 : Disjoint (Ioc p t) (Ioo t b ∪ Ici b) := by
      rw [Set.disjoint_left]; intro y hy hy'
      rcases hy' with hy' | hy'
      · exact absurd hy.2 (not_le.2 hy'.1)
      · have : t < y := htb.trans_le hy'; exact absurd hy.2 (not_le.2 this)
    have hd3 : Disjoint ({p} : Set ℝ) (Ioc p t ∪ (Ioo t b ∪ Ici b)) := by
      rw [Set.disjoint_singleton_left]
      simp only [mem_union, mem_Ioc, mem_Ioo, mem_Ici, lt_self_iff_false, false_and, false_or]
      rintro (⟨h, _⟩ | h)
      · exact absurd (hpt.trans h) (lt_irrefl _)
      · exact absurd hpb (not_lt.2 h)
    have hI2 : IntegrableOn (virtualValue μ) (Ioo t b ∪ Ici b) μ := hA.union htopi
    have hI3 : IntegrableOn (virtualValue μ) (Ioc p t ∪ (Ioo t b ∪ Ici b)) μ := hIoci.union hI2
    refine ⟨hset ▸ hpI.union hI3, ?_⟩
    rw [hset, setIntegral_union hd3 (measurableSet_Ioc.union (measurableSet_Ioo.union measurableSet_Ici))
      hpI hI3, setIntegral_null μ hp0,
      setIntegral_union hd2 (measurableSet_Ioo.union measurableSet_Ici) hIoci hI2,
      setIntegral_union hd1 measurableSet_Ici hA htopi, hIoc, htop]
    ring
  obtain ⟨hint, _⟩ := hdecomp t0 le_rfl ht0b
  refine ⟨hint, ?_⟩
  -- pass to the limit `t → b⁻`
  set tk : ℕ → ℝ := fun k => b - (b - t0) / ((k : ℝ) + 2) with htk
  have htk0 : ∀ k, t0 ≤ tk k := by
    intro k
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : (b - t0) / ((k : ℝ) + 2) ≤ b - t0 := by
      rw [div_le_iff₀ h2]; nlinarith
    simp only [htk]; linarith
  have htkb : ∀ k, tk k < b := by
    intro k
    have : 0 < (b - t0) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    simp only [htk]; linarith
  have htk_mono : Monotone tk := by
    intro i j hij
    simp only [htk]
    have : (b - t0) / ((j : ℝ) + 2) ≤ (b - t0) / ((i : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast by omega)
    linarith
  have htk_lim : Tendsto tk atTop (𝓝[<] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall htkb⟩
    have : Tendsto (fun k : ℕ => (b - t0) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [htk] using (tendsto_const_nhds (x := b)).sub this
  -- limits of the pieces
  have hS : Tendsto (fun k => tk k * (1 - cdf μ (tk k))) atTop (𝓝 (b * survival μ b)) := by
    have h1 : Tendsto (fun k => survival μ (tk k)) atTop (𝓝 (survival μ b)) :=
      (tendsto_survival_left μ b).comp htk_lim
    have h2 : Tendsto tk atTop (𝓝 b) := tendsto_nhdsWithin_iff.1 htk_lim |>.1
    refine (h2.mul h1).congr fun k => ?_
    rw [survival_eq_below_top μ hμ hb (htkb k)]
  have hInt : Tendsto (fun k => ∫ x in Ioo (tk k) b, virtualValue μ x ∂μ) atTop (𝓝 0) := by
    have hanti : Antitone fun k => Ioo (tk k) b := fun i j hij =>
      Ioo_subset_Ioo_left (htk_mono hij)
    have := tendsto_setIntegral_of_antitone (μ := μ) (f := virtualValue μ)
      (fun k => measurableSet_Ioo) hanti ⟨0, hIoo _ (htk0 0)⟩
    have hempty : (⋂ k, Ioo (tk k) b) = ∅ := by
      ext y
      simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false, not_forall]
      by_cases hy : y < b
      · have hlim : Tendsto tk atTop (𝓝 b) := tendsto_nhdsWithin_iff.1 htk_lim |>.1
        obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds hy)).exists
        exact ⟨k, fun h => absurd h.1 (not_lt.2 hk.le)⟩
      · exact ⟨0, fun h => hy h.2⟩
    rw [hempty, Measure.restrict_empty, integral_zero_measure] at this
    exact this
  have hconst : Tendsto (fun k => (p * (1 - cdf μ p) - tk k * (1 - cdf μ (tk k))) +
      ∫ x in Ioo (tk k) b, virtualValue μ x ∂μ + b * survival μ b) atTop
      (𝓝 ((p * (1 - cdf μ p) - b * survival μ b) + 0 + b * survival μ b)) :=
    ((tendsto_const_nhds.sub hS).add hInt).add tendsto_const_nhds
  have heq : ∀ k, ∫ x in Ici p, virtualValue μ x ∂μ = (p * (1 - cdf μ p) - tk k * (1 - cdf μ (tk k))) +
      ∫ x in Ioo (tk k) b, virtualValue μ x ∂μ + b * survival μ b := fun k =>
    (hdecomp (tk k) (htk0 k) (htkb k)).2
  have hlim2 := tendsto_nhds_unique (tendsto_const_nhds.congr heq) hconst
  rw [hlim2, survival_eq_below_top μ hμ hb hpb]
  ring

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n : ℕ}

/-- Winner event with a common threshold `x` on the virtual values. -/
def winSet (laws : Fin n → Measure ℝ) (x : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {w | w i ∈ vvDomain (laws i) ∧ x ≤ virtualValue (laws i) (w i) ∧
    (∀ j, w j ∈ vvDomain (laws j) → virtualValue (laws j) (w j) ≤ virtualValue (laws i) (w i)) ∧
    (∀ j, j < i → w j ∈ vvDomain (laws j) →
      virtualValue (laws j) (w j) < virtualValue (laws i) (w i))}

/-- Some agent has a real virtual value at least `x`. -/
def anySet (laws : Fin n → Measure ℝ) (x : ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ i, w i ∈ vvDomain (laws i) ∧ x ≤ virtualValue (laws i) (w i)}

theorem measurableSet_anySet (laws : Fin n → Measure ℝ) (x : ℝ) :
    MeasurableSet (anySet laws x) := by
  have : anySet laws x = ⋃ i, ({w : Fin n → ℝ | w i ∈ vvDomain (laws i)} ∩
      {w | x ≤ virtualValue (laws i) (w i)}) := by
    ext w; simp [anySet]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    ((measurable_pi_apply i) (measurableSet_vvDomain _)).inter
      (measurableSet_le measurable_const ((measurable_virtualValue _).comp (measurable_pi_apply i)))

theorem winSet_disjoint (laws : Fin n → Measure ℝ) (x : ℝ) {i k : Fin n} (hik : i ≠ k) :
    Disjoint (winSet laws x i) (winSet laws x k) := by
  rw [Set.disjoint_left]
  rintro w ⟨hi1, _, hi3, hi4⟩ ⟨hk1, _, hk3, hk4⟩
  rcases lt_or_gt_of_ne hik with h | h
  · have := hk4 i h hi1; have := hi3 k hk1; linarith
  · have := hi4 k h hk1; have := hk3 i hi1; linarith

theorem iUnion_winSet (laws : Fin n → Measure ℝ) (x : ℝ) :
    ⋃ i, winSet laws x i = anySet laws x := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, h1, h2, _⟩; exact ⟨i, h1, h2⟩
  · rintro ⟨i0, h1, h2⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun j => w j ∈ vvDomain (laws j)
    have hS : S.Nonempty := ⟨i0, by simp [S, h1]⟩
    let φ : Fin n → ℝ := fun j => virtualValue (laws j) (w j)
    let mx := S.sup' hS φ
    let T : Finset (Fin n) := S.filter fun j => φ j = mx
    have hT : T.Nonempty := by
      obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS φ
      exact ⟨j, by simp [T, hj, hjm, mx]⟩
    let i := T.min' hT
    have hiT : i ∈ T := Finset.min'_mem T hT
    have hiS : i ∈ S := (Finset.mem_filter.1 hiT).1
    have hiφ : φ i = mx := (Finset.mem_filter.1 hiT).2
    have hiD : w i ∈ vvDomain (laws i) := (Finset.mem_filter.1 hiS).2
    have hle : ∀ j, w j ∈ vvDomain (laws j) → φ j ≤ φ i := by
      intro j hj
      rw [hiφ]
      exact Finset.le_sup' φ (by simp [S, hj])
    refine ⟨i, hiD, ?_, hle, ?_⟩
    · have := hle i0 h1; exact le_trans h2 this
    · intro j hji hj
      rcases (hle j hj).lt_or_eq with h | h
      · exact h
      · exfalso
        have hjT : j ∈ T := by simp [T, S, hj, h, hiφ]
        have := Finset.min'_le T j hjT
        exact absurd hji (not_lt.2 this)

theorem measurableSet_winSet (laws : Fin n → Measure ℝ) (x : ℝ) (i : Fin n) :
    MeasurableSet (winSet laws x i) := by
  have hD : ∀ j, MeasurableSet {v : Fin n → ℝ | v j ∈ vvDomain (laws j)} := fun j =>
    (measurable_pi_apply j) (measurableSet_vvDomain _)
  have hV : ∀ j, Measurable fun v : Fin n → ℝ => virtualValue (laws j) (v j) := fun j =>
    (measurable_virtualValue _).comp (measurable_pi_apply j)
  have e : winSet laws x i =
      {v | v i ∈ vvDomain (laws i)} ∩ {v | x ≤ virtualValue (laws i) (v i)} ∩
        (⋂ j, ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) ≤ virtualValue (laws i) (v i)})) ∩
        (⋂ j, ⋂ (_ : j < i), ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) < virtualValue (laws i) (v i)})) := by
    ext v
    simp only [winSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun j => (em _).elim (fun h => Or.inr (h3 j h)) Or.inl⟩,
        fun j hj => (em _).elim (fun h => Or.inr (h4 j hj h)) Or.inl⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun j hj => (h3 j).resolve_left (not_not.2 hj),
        fun j hji hj => (h4 j hji).resolve_left (not_not.2 hj)⟩
  rw [e]
  refine ((hD i).inter (measurableSet_le measurable_const (hV i))).inter
    (MeasurableSet.iInter fun j => (hD j).compl.union (measurableSet_le (hV j) (hV i))) |>.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hD j).compl.union (measurableSet_lt (hV j) (hV i)))

theorem sum_winSet (laws : Fin n → Measure ℝ) (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (x : ℝ) :
    ∑ i, (P (winSet laws x i)).toReal = (P (anySet laws x)).toReal := by
  rw [← iUnion_winSet, measure_iUnion (fun i k hik => winSet_disjoint laws x hik)
    (measurableSet_winSet laws x), ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _),
    tsum_fintype]

/-- Principal's utility for identical reward profiles. -/
theorem utility_identical {m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (hγ : ∀ i, gamma I i = γ)
    (t : Fin m → ℝ) :
    principalUtility I t = (∑ j, γ j - ∑ j, t j * γ j) *
      ∑ i, ((Measure.pi fun j => contribLaw I j)
        (winSet (contribLaw I) (∑ j, γ j - ∑ j, t j * γ j) i)).toReal := by
  set r := ∑ j, γ j
  set s := ∑ j, t j * γ j
  have hrew : ∀ i, reward I i = r := fun i => by simp [reward, hγ, r]
  have hpay : ∀ i, payment I t i = s := fun i => by simp [payment, hγ, s]
  have hshare : ∀ i, principalShare I t i = r - s := fun i => by
    simp only [principalShare, hγ, r, s, sub_mul, one_mul, Finset.sum_sub_distrib]
  -- part (i)
  simp only [principalUtility, principalUtilityOf, optMech, costLaw]
  have hint := integral_pi_negShift I.G (payment I t)
    (fun v => ∑ i, principalShare I t i * vwmAlloc (contractedLaw I t) v i)
  have hcp : ∀ c, contractedProfile I t c = fun j => payment I t j - c j := fun c => rfl
  simp only [hcp]
  rw [← hint, show (Measure.pi fun j => (I.G j).map fun c => payment I t j - c) =
    Measure.pi (contractedLaw I t) from rfl]
  have hind : ∀ i, (fun v => vwmAlloc (contractedLaw I t) v i) =
      Set.indicator {w | vwmWins (contractedLaw I t) w i} (1 : (Fin n → ℝ) → ℝ) := by
    intro i; funext v
    simp only [vwmAlloc, Set.indicator]
    rfl
  rw [integral_finsetSum]
  swap
  · intro i _
    apply Integrable.const_mul
    rw [hind i]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_vwmWins _ i)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hind i, integral_indicator_one (measurableSet_vwmWins _ i), hshare]
  congr 1
  -- translate the product law
  have hlaw : contractedLaw I t = fun j => (contribLaw I j).map fun w => w + (s - r) := by
    funext j; rw [contractedLaw_eq_map, hpay, hrew]
  have hpi : Measure.pi (contractedLaw I t) =
      (Measure.pi fun j => contribLaw I j).map fun w j => w j + (s - r) := by
    rw [hlaw]
    exact (Measure.pi_map_pi (f := fun _ w => w + (s - r)) (fun j => by fun_prop)).symm
  rw [hpi, Measure.real, Measure.map_apply (by fun_prop) (measurableSet_vwmWins _ i)]
  congr 2
  ext w
  simp only [mem_preimage, mem_setOf_eq, vwmWins, winSet, hlaw, mem_vvDomain_map_add,
    virtualValue_map_add, add_sub_cancel_right]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem contribLaw_Ioi {n m : ℕ} (I : Instance n m) (i : Fin n) :
    contribLaw I i (Ioi (reward I i)) = 0 := by
  unfold contribLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  apply measure_mono_null _ (I.G_nonneg i)
  intro c hc
  simp only [mem_preimage, mem_Ioi] at hc
  simp only [mem_Iio]; linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n m : ℕ}

theorem vwmWins_unique (laws : Fin n → Measure ℝ) (v : Fin n → ℝ) {i k : Fin n}
    (hi : vwmWins laws v i) (hk : vwmWins laws v k) : i = k := by
  by_contra hik
  obtain ⟨hi1, _, hi3, hi4⟩ := hi
  obtain ⟨hk1, _, hk3, hk4⟩ := hk
  rcases lt_or_gt_of_ne hik with h | h
  · have := hk4 i h hi1; have := hi3 k hk1; linarith
  · have := hi4 k h hk1; have := hk3 i hi1; linarith

theorem principalShare_eq (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    principalShare I t i = reward I i - payment I t i := by
  simp only [principalShare, reward, payment, sub_mul, one_mul, Finset.sum_sub_distrib]

theorem ae_costs_nonneg (I : Instance n m) :
    ∀ᵐ c ∂(Measure.pi I.G), ∀ i, 0 ≤ c i := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂(I.G i), 0 ≤ x := by
    rw [ae_iff]
    have e : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext a; simp
    rw [e]; exact I.G_nonneg i
  exact (measurePreserving_eval I.G i).quasiMeasurePreserving.ae h

theorem measurable_vwmAlloc (laws : Fin n → Measure ℝ) (i : Fin n) :
    Measurable fun v => vwmAlloc laws v i := by
  classical
  have : (fun v => vwmAlloc laws v i) = fun v => if vwmWins laws v i then (1 : ℝ) else 0 := by
    funext v; simp only [vwmAlloc]
  rw [this]
  exact Measurable.ite (measurableSet_vwmWins laws i) measurable_const measurable_const

theorem measurable_sbInt (μ : Measure ℝ) :
    Measurable fun w : Fin n → ℝ => max (⨆ i, virtualValue μ (w i)) 0 :=
  (Measurable.iSup fun i => (measurable_virtualValue μ).comp (measurable_pi_apply i)).max
    measurable_const

theorem measurable_fbInt :
    Measurable fun w : Fin n → ℝ => max (⨆ i, w i) 0 :=
  (Measurable.iSup fun i => measurable_pi_apply i).max measurable_const

/-- The second-best benchmark as an integral over costs. -/
theorem secondBest_eq_cost (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ) (f : (Fin n → ℝ) → ℝ) :
    ∫ w, f w ∂(Measure.pi fun _ : Fin n => μ) = ∫ c, f (fun j => r - c j) ∂(Measure.pi I.G) := by
  have hpi : (Measure.pi fun _ : Fin n => μ) = Measure.pi fun j => (I.G j).map fun c => r - c := by
    congr 1; funext j; rw [← hF j]; simp only [contribLaw, hrew]
  rw [hpi]
  exact integral_pi_negShift I.G (fun _ => r) f

/-- `U(t) ≤ U_sb` for every `t`, when all agents share the reward `r` and the law `μ`. -/
theorem utility_le_secondBest (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ)
    (t : Fin m → ℝ) : principalUtility I t ≤ secondBest μ n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlaw : ∀ i, contractedLaw I t i = μ.map fun w => w + (payment I t i - r) := by
    intro i; rw [contractedLaw_eq_map, hF, hrew]
  unfold secondBest
  rw [secondBest_eq_cost I μ r hrew hF]
  simp only [principalUtility, principalUtilityOf, optMech, costLaw]
  have hμr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I ⟨0, hn⟩; rwa [hF, hrew] at this
  apply integral_mono_ae
  · apply integrable_finset_sum
    intro i _
    apply Integrable.const_mul
    apply Integrable.of_bound (C := 1)
    · exact ((measurable_vwmAlloc _ i).comp
        (show Measurable fun c : Fin n → ℝ => contractedProfile I t c by
          unfold contractedProfile; fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun c => ?_
      classical
      simp only [Function.comp, vwmAlloc]
      split_ifs <;> simp
  · apply Integrable.of_bound (C := max r 0)
    · exact (measurable_sbInt μ |>.comp (by fun_prop :
        Measurable fun c : Fin n → ℝ => fun j => r - c j)).aestronglyMeasurable
    · filter_upwards [ae_costs_nonneg I] with c hc
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      apply max_le_max_right
      apply ciSup_le
      intro i
      have := virtualValue_le μ (r - c i)
      linarith [hc i]
  · refine Eventually.of_forall fun c => ?_
    classical
    show ∑ i, principalShare I t i * vwmAlloc (contractedLaw I t) (contractedProfile I t c) i ≤
      max (⨆ i, virtualValue μ (r - c i)) 0
    by_cases h : ∃ i, vwmWins (contractedLaw I t) (contractedProfile I t c) i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simp only [vwmAlloc, if_pos hi, mul_one, principalShare_eq, hrew]
        obtain ⟨h1, h2, _, _⟩ := hi
        rw [hlaw i, virtualValue_map_add] at h2
        simp only [contractedProfile] at h2
        have h3 : r - payment I t i ≤ virtualValue μ (r - c i) := by
          have e : payment I t i - c i - (payment I t i - r) = r - c i := by ring
          rw [e] at h2; linarith
        calc r - payment I t i ≤ virtualValue μ (r - c i) := h3
          _ ≤ ⨆ j, virtualValue μ (r - c j) :=
            le_ciSup (Finite.bddAbove_range fun j => virtualValue μ (r - c j)) i
          _ ≤ _ := le_max_left _ _
      · intro k _ hki
        have : ¬ vwmWins (contractedLaw I t) (contractedProfile I t c) k := fun hk =>
          hki (vwmWins_unique _ _ hk hi)
        simp [vwmAlloc, this]
      · simp
    · push Not at h
      have : ∀ i, vwmAlloc (contractedLaw I t) (contractedProfile I t c) i = 0 := fun i => by
        simp [vwmAlloc, h i]
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact le_max_right _ _

/-- `U_sb ≤ U_fb`. -/
theorem secondBest_le_firstBest (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hn : 0 < n) (hμr : μ (Ioi r) = 0) : secondBest μ n ≤ firstBest μ n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hae : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => μ), ∀ i, w i ≤ r := by
    rw [ae_all_iff]; intro i
    have h : ∀ᵐ x ∂μ, x ≤ r := by
      rw [ae_iff]
      have e : {a : ℝ | ¬ a ≤ r} = Ioi r := by ext a; simp
      rw [e]; exact hμr
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h
  unfold secondBest firstBest
  apply integral_mono_ae
  · apply Integrable.of_bound (C := max r 0) (measurable_sbInt μ).aestronglyMeasurable
    filter_upwards [hae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le_max_right
    exact ciSup_le fun i => (virtualValue_le μ (w i)).trans (hw i)
  · apply Integrable.of_bound (C := max r 0) measurable_fbInt.aestronglyMeasurable
    filter_upwards [hae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max_right _ (ciSup_le hw)
  · refine Eventually.of_forall fun w => max_le_max_right _ ?_
    exact ciSup_mono (Finite.bddAbove_range _) fun i => virtualValue_le μ (w i)

/-- `U* ≤ U_sb`, and `U(t) ≤ U*` for every contract `t`. -/
theorem optimalPayoff_le_secondBest (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ) :
    optimalPayoff I ≤ secondBest μ n := by
  refine csSup_le ?_ ?_
  · exact ⟨principalUtility I 0, 0, fun _ => le_rfl, rfl⟩
  rintro _ ⟨t, _, rfl⟩
  exact utility_le_secondBest I μ r hn hrew hF t

theorem utility_le_optimalPayoff (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ)
    (t : Fin m → ℝ) (ht : IsContract t) : principalUtility I t ≤ optimalPayoff I :=
  le_csSup ⟨secondBest μ n, by rintro _ ⟨s, _, rfl⟩; exact utility_le_secondBest I μ r hn hrew hF s⟩
    ⟨t, ht, rfl⟩

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n : ℕ}

theorem anySet_anti (laws : Fin n → Measure ℝ) {x y : ℝ} (hxy : x ≤ y) :
    anySet laws y ⊆ anySet laws x := by
  rintro w ⟨i, h1, h2⟩; exact ⟨i, h1, le_trans hxy h2⟩

theorem iInter_anySet (laws : Fin n → Measure ℝ) (x : ℝ) :
    ⋂ u > -x, anySet laws (-u) = anySet laws x := by
  ext w
  simp only [mem_iInter, gt_iff_lt]
  constructor
  · intro h
    -- for each u > -x some agent has vv ≥ -u; pick the agent with the largest vv among vvDom
    by_contra hne
    simp only [anySet, mem_setOf_eq, not_exists, not_and, not_le] at hne
    -- all real virtual values are < x
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun j => w j ∈ vvDomain (laws j)
    have h0 := h (-x + 1) (by linarith)
    obtain ⟨i0, hi0, _⟩ := h0
    have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
    let φ : Fin n → ℝ := fun j => virtualValue (laws j) (w j)
    let mx := S.sup' hS φ
    obtain ⟨j0, hj0S, hj0⟩ := Finset.exists_mem_eq_sup' hS φ
    have hmx : mx < x := by
      rw [show mx = φ j0 from hj0]
      exact hne j0 (Finset.mem_filter.1 hj0S).2
    obtain ⟨i, hi, hiv⟩ := h (-((mx + x) / 2)) (by linarith)
    have : φ i ≤ mx := Finset.le_sup' φ (by simp [S, hi])
    simp only [neg_neg] at hiv
    have : virtualValue (laws i) (w i) = φ i := rfl
    linarith
  · intro hw u hu
    exact anySet_anti laws (by linarith) hw

theorem tendsto_anySet (laws : Fin n → Measure ℝ) (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (x : ℝ) :
    Tendsto (fun y => (P (anySet laws y)).toReal) (𝓝[<] x) (𝓝 (P (anySet laws x)).toReal) := by
  have h1 := tendsto_measure_biInter_gt (μ := P) (s := fun u => anySet laws (-u)) (a := -x)
    (fun u _ => (measurableSet_anySet laws _).nullMeasurableSet)
    (fun i j _ hij => anySet_anti laws (by linarith))
    ⟨-x + 1, by linarith, measure_ne_top _ _⟩
  rw [iInter_anySet] at h1
  have h2 := h1.comp (tendsto_neg_nhdsLT (a := x))
  have h3 : Tendsto (fun y => P (anySet laws y)) (𝓝[<] x) (𝓝 (P (anySet laws x))) := by
    refine h2.congr fun y => ?_
    simp
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3

theorem usc_anySet (laws : Fin n → Measure ℝ) (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (r : ℝ) :
    UpperSemicontinuousOn (fun x => x * (P (anySet laws x)).toReal) (Icc 0 r) := by
  intro x hx c hc
  set g := fun y => (P (anySet laws y)).toReal
  have hg0 : 0 ≤ g x := ENNReal.toReal_nonneg
  apply eventually_nhdsWithin_of_eventually_nhds
  rw [← nhdsLT_sup_nhdsGE x, eventually_sup]
  constructor
  · have ht : Tendsto (fun y => y * g y) (𝓝[<] x) (𝓝 (x * g x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_anySet laws P x)
    exact ht.eventually (gt_mem_nhds hc)
  · have ht : Tendsto (fun y => y * g x) (𝓝[≥] x) (𝓝 (x * g x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds
    filter_upwards [ht.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with y hy hyx
    have hy0 : 0 ≤ y := le_trans hx.1 hyx
    have : g y ≤ g x := ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (anySet_anti laws hyx))
    calc y * g y ≤ y * g x := mul_le_mul_of_nonneg_left this hy0
      _ < c := hy

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

/-- `U(t) = h(r - ⟨t,γ⟩)` with `h x = x · P(some real vv ≥ x)`. -/
theorem utility_identical' {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ)
    (hγ : ∀ i, gamma I i = γ) (t : Fin m → ℝ) :
    principalUtility I t = (∑ j, γ j - ∑ j, t j * γ j) *
      ((Measure.pi fun j => contribLaw I j)
        (anySet (contribLaw I) (∑ j, γ j - ∑ j, t j * γ j))).toReal := by
  rw [utility_identical I γ hγ t, sum_winSet]

theorem linear_sum {m : ℕ} (γ : Fin m → ℝ) (α : ℝ) :
    ∑ j, γ j - ∑ j, linearContract m α j * γ j = (1 - α) * ∑ j, γ j := by
  simp only [linearContract, ← Finset.mul_sum]; ring

/-- Existence of an optimal linear contract for identical reward profiles. -/
theorem exists_optimal_linear {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ)
    (hγ : ∀ i, gamma I i = γ) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
      optimalPayoff I = principalUtility I (linearContract m α) := by
  have hopt : ∀ α : ℝ, 0 ≤ α → (∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m α)) →
      optimalPayoff I = principalUtility I (linearContract m α) := by
    intro α hα h
    have hg : IsGreatest (principalUtility I '' {t | IsContract t})
        (principalUtility I (linearContract m α)) :=
      ⟨⟨linearContract m α, fun _ => hα, rfl⟩, by
        rintro _ ⟨t, ht, rfl⟩; exact h t ht⟩
    exact hg.csSup_eq
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
    have h0 : ∀ t, principalUtility I t = 0 := fun t => by
      rw [utility_identical I γ hγ t]; simp
    have : ∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m 0) := fun t _ => by
      rw [h0, h0]
    exact ⟨this, hopt 0 le_rfl this⟩
  · set r := ∑ j, γ j with hr
    have hγnn : ∀ j, 0 ≤ γ j := fun j => by
      rw [← hγ ⟨0, hn⟩]; exact mul_nonneg (I.lam_nonneg j) (I.rho_nonneg _ j)
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun j _ => hγnn j
    set P := Measure.pi fun j => contribLaw I j
    set h := fun x => x * (P (anySet (contribLaw I) x)).toReal with hh
    obtain ⟨xs, hxs, hmax⟩ := (usc_anySet (contribLaw I) P r).exists_isMaxOn
      (⟨0, le_rfl, hr0⟩ : (Icc (0 : ℝ) r).Nonempty) isCompact_Icc
    have hU : ∀ t, principalUtility I t = h (r - ∑ j, t j * γ j) := fun t =>
      utility_identical' I γ hγ t
    set α : ℝ := if r = 0 then 0 else 1 - xs / r with hαdef
    have hαx : r - ∑ j, linearContract m α j * γ j = xs := by
      rw [linear_sum]
      by_cases h0 : r = 0
      · have : xs = 0 := le_antisymm (h0 ▸ hxs.2) hxs.1
        simp [hαdef, h0, this, ← hr]
      · simp only [hαdef, h0, if_false]
        field_simp
        ring
    have hαI : α ∈ Icc (0 : ℝ) 1 := by
      by_cases h0 : r = 0
      · simp [hαdef, h0]
      · simp only [hαdef, h0, if_false]
        have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
        constructor
        · rw [sub_nonneg, div_le_one hrpos]; exact hxs.2
        · have : 0 ≤ xs / r := div_nonneg hxs.1 hr0
          linarith
    have hbound : ∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m α) := by
      intro t ht
      rw [hU, hU, hαx]
      have hs0 : 0 ≤ ∑ j, t j * γ j := Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (hγnn j)
      by_cases hsr : ∑ j, t j * γ j ≤ r
      · exact hmax ⟨by linarith, by linarith⟩
      · have h1 : h (r - ∑ j, t j * γ j) ≤ 0 := by
          simp only [hh]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg
        have h2 : h 0 ≤ h xs := hmax ⟨le_rfl, hr0⟩
        have h3 : h 0 = 0 := by simp [hh]
        linarith
    exact ⟨α, hαI, hbound, hopt α hαI.1 hbound⟩

end CMDAux

open CMDAux ContractMechDesigner in
theorem part_ii_solution :
    ∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ), Admissible I → (∀ i, gamma I i = γ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      ∀ α ∈ Icc (0 : ℝ) 1,
        principalUtility I (linearContract m α) =
          ∑ i, (1 - α) * (∑ j, γ j) *
            ((Measure.pi fun j => contribLaw I j)
              {w | w i ∈ vvDomain (contribLaw I i) ∧
                (1 - α) * (∑ j, γ j) ≤ virtualValue (contribLaw I i) (w i) ∧
                (∀ j, w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) ≤ virtualValue (contribLaw I i) (w i)) ∧
                (∀ j, j < i → w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) < virtualValue (contribLaw I i) (w i))}).toReal := by
  intro n m I γ _ hγ
  refine ⟨exists_optimal_linear I γ hγ, fun α _ => ?_⟩
  rw [utility_identical I γ hγ, linear_sum, Finset.mul_sum]
  rfl


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n : ℕ}

theorem survival_maxLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : 0 < n) (z : ℝ) :
    survival (maxLaw μ n) z =
      ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}).toReal := by
  unfold survival maxLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext w
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [mem_preimage, mem_Ici, mem_setOf_eq]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := w)
    exact ⟨i, hi ▸ h⟩
  · rintro ⟨i, hi⟩
    exact le_trans hi (le_ciSup (Finite.bddAbove_range w) i)

theorem measurableSet_exists_ge (z : ℝ) : MeasurableSet {w : Fin n → ℝ | ∃ i, z ≤ w i} := by
  have : {w : Fin n → ℝ | ∃ i, z ≤ w i} = ⋃ i, (fun w : Fin n → ℝ => w i) ⁻¹' Ici z := by
    ext w; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i measurableSet_Ici

/-- The set where some coordinate is outside `vvDomain` is null. -/
theorem pi_null_notVV (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) :
    (Measure.pi fun _ : Fin n => μ) {w | ∃ i, w i ∉ vvDomain μ} = 0 := by
  have : {w : Fin n → ℝ | ∃ i, w i ∉ vvDomain μ} =
      ⋃ i, (Function.eval i) ⁻¹' (vvDomain μ)ᶜ := by
    ext w; simp
  rw [this, measure_iUnion_null_iff]
  intro i
  exact Measure.pi_eval_preimage_null _ (ae_vvDomain μ hμ hr)

/-- Claim A. -/
theorem claimA (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) {z : ℝ} (hz : z ∈ vvDomain μ) :
    ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}).toReal ≤
      ((Measure.pi fun _ : Fin n => μ) (anySet (fun _ => μ) (virtualValue μ z))).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  calc (Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}
      ≤ (Measure.pi fun _ : Fin n => μ) (anySet (fun _ => μ) (virtualValue μ z) ∪
          {w | ∃ i, w i ∉ vvDomain μ}) := by
        apply measure_mono
        rintro w ⟨i, hi⟩
        by_cases hw : w i ∈ vvDomain μ
        · left; exact ⟨i, hw, hμ.regular.1 hz hw hi⟩
        · right; exact ⟨i, hw⟩
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [pi_null_notVV μ hμ hr, add_zero]

/-- Claim B: the smallest point with virtual value `≥ x`. -/
theorem claimB (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {x : ℝ}
    (hx : 0 < x) (hT : ∃ y ∈ vvDomain μ, x ≤ virtualValue μ y) :
    ∃ zx ∈ vvDomain μ, x ≤ virtualValue μ zx ∧
      ∀ y ∈ vvDomain μ, x ≤ virtualValue μ y → zx ≤ y := by
  set T := {y | y ∈ vvDomain μ ∧ x ≤ virtualValue μ y} with hTdef
  have hTne : T.Nonempty := by obtain ⟨y, h1, h2⟩ := hT; exact ⟨y, h1, h2⟩
  have hTbdd : BddBelow T := ⟨x, fun y hy => le_trans hy.2 (virtualValue_le μ y)⟩
  set zx := sInf T
  have hlow : ∀ y ∈ T, zx ≤ y := fun y hy => csInf_le hTbdd hy
  have hzs : zx ∈ μ.support := by
    have h1 : zx ∈ closure T := csInf_mem_closure hTne hTbdd
    have h2 : closure T ⊆ μ.support :=
      closure_minimal (fun y hy => hy.1.1) Measure.isClosed_support
    exact h2 h1
  by_cases hzT : zx ∈ T
  · exact ⟨zx, hzT.1, hzT.2, fun y hy hxy => hlow y ⟨hy, hxy⟩⟩
  · -- points of T accumulate at zx from the right
    have hfreq : ∃ᶠ y in 𝓝[>] zx, y ∈ T := by
      rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
      intro U hzU hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU zx hzU
      obtain ⟨y, hyT, hylt⟩ := exists_lt_of_csInf_lt hTne (show sInf T < zx + ε by linarith)
      have hzy : zx < y := lt_of_le_of_ne (hlow y hyT) (fun h => hzT (h ▸ hyT))
      refine ⟨y, hball ?_, hyT, hzy⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨y0, hy0T, hzy0⟩ := (hfreq.and_eventually self_mem_nhdsWithin).exists
    have hcdf : cdf μ zx < 1 := cdf_lt_one_of_lt_top μ hy0T.1.1 hzy0
    set G : ℝ → ℝ := fun y => (y - x) * density μ y - (1 - cdf μ y)
    have hGT : ∀ y ∈ T, 0 ≤ G y := by
      rintro y ⟨⟨_, hy1 | hyd⟩, hxy⟩
      · simp only [G, hy1, sub_self, sub_zero]
        have : virtualValue μ y = y := virtualValue_top μ hy1
        exact mul_nonneg (by linarith) (density_nonneg μ y)
      · simp only [virtualValue] at hxy
        simp only [G]
        have : (1 - cdf μ y) / density μ y ≤ y - x := by linarith
        rw [div_le_iff₀ hyd] at this
        linarith
    have hGc : ContinuousWithinAt G (Ioi zx) zx := by
      have h1 : ContinuousWithinAt (density μ) (Ioi zx) zx :=
        (hμ.density_rightContinuous zx).mono Ioi_subset_Ici_self
      have h2 : ContinuousWithinAt (cdf μ) (Ioi zx) zx :=
        ((cdf μ).right_continuous zx).mono Ioi_subset_Ici_self
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul h1).sub
        (continuousWithinAt_const.sub h2)
    have hG0 : 0 ≤ G zx :=
      isClosed_Ici.mem_of_frequently_of_tendsto (hfreq.mono fun y hy => hGT y hy) hGc.tendsto
    have hd : 0 < density μ zx := by
      rcases (density_nonneg μ zx).lt_or_eq with h | h
      · exact h
      · simp only [G, ← h, mul_zero, zero_sub] at hG0; linarith
    refine ⟨zx, ⟨hzs, Or.inr hd⟩, ?_, fun y hy hxy => hlow y ⟨hy, hxy⟩⟩
    simp only [virtualValue]
    have : (1 - cdf μ zx) / density μ zx ≤ zx - x := by
      rw [div_le_iff₀ hd]; simp only [G] at hG0; linarith
    linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n m : ℕ}

/-- Principal's utility when all rewards equal `r` and all payments equal `s`. -/
theorem utility_uniform (I : Instance n m) (r s : ℝ) (t : Fin m → ℝ)
    (hrew : ∀ i, reward I i = r) (hpay : ∀ i, payment I t i = s) :
    principalUtility I t = (r - s) *
      ((Measure.pi fun j => contribLaw I j) (anySet (contribLaw I) (r - s))).toReal := by
  have hshare : ∀ i, principalShare I t i = r - s := fun i => by
    rw [principalShare_eq, hrew, hpay]
  rw [← sum_winSet]
  simp only [principalUtility, principalUtilityOf, optMech, costLaw]
  have hint := integral_pi_negShift I.G (payment I t)
    (fun v => ∑ i, principalShare I t i * vwmAlloc (contractedLaw I t) v i)
  have hcp : ∀ c, contractedProfile I t c = fun j => payment I t j - c j := fun c => rfl
  simp only [hcp]
  rw [← hint, show (Measure.pi fun j => (I.G j).map fun c => payment I t j - c) =
    Measure.pi (contractedLaw I t) from rfl]
  have hind : ∀ i, (fun v => vwmAlloc (contractedLaw I t) v i) =
      Set.indicator {w | vwmWins (contractedLaw I t) w i} (1 : (Fin n → ℝ) → ℝ) := by
    intro i; funext v
    simp only [vwmAlloc, Set.indicator]
    rfl
  rw [integral_finsetSum]
  swap
  · intro i _
    apply Integrable.const_mul
    rw [hind i]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_vwmWins _ i)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hind i, integral_indicator_one (measurableSet_vwmWins _ i), hshare]
  congr 1
  have hlaw : contractedLaw I t = fun j => (contribLaw I j).map fun w => w + (s - r) := by
    funext j; rw [contractedLaw_eq_map, hpay, hrew]
  have hpi : Measure.pi (contractedLaw I t) =
      (Measure.pi fun j => contribLaw I j).map fun w j => w j + (s - r) := by
    rw [hlaw]
    exact (Measure.pi_map_pi (f := fun _ w => w + (s - r)) (fun j => by fun_prop)).symm
  rw [hpi, Measure.real, Measure.map_apply (by fun_prop) (measurableSet_vwmWins _ i)]
  congr 2
  ext w
  simp only [mem_preimage, mem_setOf_eq, vwmWins, winSet, hlaw, mem_vvDomain_map_add,
    virtualValue_map_add, add_sub_cancel_right]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩

theorem payment_linear (I : Instance n m) (α : ℝ) (i : Fin n) :
    payment I (linearContract m α) i = α * reward I i := by
  simp [payment, linearContract, reward, Finset.mul_sum]

/-- Utility of the linear contract `α` with identical rewards `r`. -/
theorem utility_linear (I : Instance n m) (r α : ℝ) (hrew : ∀ i, reward I i = r) :
    principalUtility I (linearContract m α) = r * (1 - α) *
      ((Measure.pi fun j => contribLaw I j) (anySet (contribLaw I) (r * (1 - α)))).toReal := by
  rw [utility_uniform I r (α * r) _ hrew (fun i => by rw [payment_linear, hrew])]
  ring_nf

/-- `Pr[∃ i, z ≤ w_i] = 1 − (1 − Pr[w ≥ z])^n`. -/
theorem prob_exists_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}).toReal = 1 - (1 - survival μ z) ^ n := by
  have hc : {w : Fin n → ℝ | ∃ i, z ≤ w i}ᶜ = Set.pi univ fun _ => Iio z := by
    ext w; simp
  have h1 := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ)
    (measurableSet_exists_ge (n := n) z)
  rw [hc, Measure.pi_pi] at h1
  have h2 : (μ (Iio z)).toReal = 1 - survival μ z := by
    unfold survival
    rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp
  have h3 : ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}) =
      1 - ∏ _ : Fin n, μ (Iio z) := by
    have := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ)
      (measurableSet_exists_ge (n := n) z).compl
    rw [compl_compl, hc, Measure.pi_pi] at this
    exact this
  rw [h3, ENNReal.toReal_sub_of_le (by
      calc ∏ _ : Fin n, μ (Iio z) ≤ ∏ _ : Fin n, (1 : ENNReal) :=
            Finset.prod_le_prod' fun _ _ => prob_le_one
        _ = 1 := by simp) ENNReal.one_ne_top,
    ENNReal.toReal_prod]
  simp [h2]

/-- Lemma C.12 with `k = 1` (survival form). -/
theorem lemma_C_12_one (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Assumption23 μ) (hmhr : IsMHR μ) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    r * (1 - α) * (1 - (1 - survival μ (r * (1 - α)) / Real.exp 1) ^ n) ≤
      principalUtility I (linearContract m α) := by
  rw [utility_linear I r α hr]
  have hlaws : contribLaw I = fun _ => μ := funext hF
  rw [hlaws]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [anySet]
  have hμr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I ⟨0, hn⟩; rwa [hF, hr] at this
  have hr0 : 0 < r := by
    by_contra h; push Not at h
    have : cdf μ 0 = 1 := cdf_eq_one_of_upper μ fun y hy =>
      (support_subset_Iic μ hμr hy).trans h
    exact absurd this hμ.nondegenerate.ne
  set x := r * (1 - α) with hx
  have hx0 : 0 ≤ x := mul_nonneg hr0.le (by linarith [hα.2])
  set P := Measure.pi fun _ : Fin n => μ
  have hP0 : 0 ≤ (P (anySet (fun _ => μ) x)).toReal := ENNReal.toReal_nonneg
  rcases hx0.eq_or_lt with hx0' | hxpos
  · rw [← hx0']; simp
  obtain ⟨b, hb, hub, hb1, hb0⟩ := exists_top μ hμ hμr
  have hS0 : 0 ≤ survival μ x := ENNReal.toReal_nonneg
  have hS1 : survival μ x ≤ 1 := survival_le_one μ x
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have hq1 : 0 ≤ 1 - survival μ x / Real.exp 1 := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  rcases lt_or_ge b x with hbx | hxb
  · have hS : survival μ x = 0 := by
      unfold survival
      have : μ (Ici x) = 0 := measure_mono_null (fun y hy => lt_of_lt_of_le hbx hy)
        (measure_Ioi_eq_zero_of_upper μ hub)
      simp [this]
    rw [hS]; simp only [zero_div, sub_zero, one_pow, sub_self, mul_zero]
    exact mul_nonneg hx0 hP0
  have hT : ∃ y ∈ vvDomain μ, x ≤ virtualValue μ y :=
    ⟨b, top_mem_vvDomain μ hb hb1, by rw [virtualValue_top μ hb1]; exact hxb⟩
  obtain ⟨zx, hzx, hxz, hmin⟩ := claimB μ hμ hxpos hT
  have hzb : zx ≤ b := hmin b (top_mem_vvDomain μ hb hb1) (by rw [virtualValue_top μ hb1]; exact hxb)
  -- survival at `zx` is at least `S(x)/e`
  have hSz : survival μ x / Real.exp 1 ≤ survival μ zx := by
    rcases le_or_gt zx x with hzx' | hzx'
    · calc survival μ x / Real.exp 1 ≤ survival μ x :=
            div_le_self hS0 he.le
        _ ≤ survival μ zx := survival_antitone μ hzx'
    · have h := survival_ge_of_hazard μ hμ hb (x := x) (z := zx) (K := 1 / (zx - x))
        (by have : 0 < zx - x := by linarith
            positivity) hzx'.le hzb
        (fun y hy hys => hazard_le_of_min μ hμ hmhr hb hy.1 hy.2 hzb hys hmin)
      have : 1 / (zx - x) * (zx - x) = 1 := by field_simp
      rw [this, Real.exp_neg, ← div_eq_mul_inv] at h
      exact h
  have hA := claimA (n := n) μ hμ hμr hzx
  have hanti := anySet_anti (fun _ : Fin n => μ) hxz
  have hB : (P (anySet (fun _ => μ) (virtualValue μ zx))).toReal ≤
      (P (anySet (fun _ => μ) x)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hanti)
  rw [prob_exists_ge] at hA
  have hpow : (1 - survival μ zx) ^ n ≤ (1 - survival μ x / Real.exp 1) ^ n := by
    apply pow_le_pow_left₀ (by linarith [survival_le_one μ zx]) (by linarith)
  apply mul_le_mul_of_nonneg_left _ hx0
  linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology Real

namespace CMDAux

/-- The exponential law of rate `1`, capped at `r`: the law of `min X r`, `X ∼ Exp(1)`. -/
noncomputable def expCap (r : ℝ) : Measure ℝ := (expMeasure 1).map fun x => min x r

instance isProb_exp1 : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

instance (r : ℝ) : IsProbabilityMeasure (expCap r) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem exp1_singleton (z : ℝ) : expMeasure 1 {z} = 0 := by
  have h : expMeasure 1 ≪ volume := by
    unfold expMeasure gammaMeasure; exact withDensity_absolutelyContinuous _ _
  exact h (Real.volume_singleton)

theorem exp1_Iio_eq (p : ℝ) : expMeasure 1 (Iio p) = expMeasure 1 (Iic p) := by
  refine le_antisymm (measure_mono Iio_subset_Iic_self) ?_
  calc expMeasure 1 (Iic p) = expMeasure 1 (Iio p ∪ {p}) := by rw [Iio_union_right]
    _ ≤ expMeasure 1 (Iio p) + expMeasure 1 {p} := measure_union_le _ _
    _ = expMeasure 1 (Iio p) := by rw [exp1_singleton, add_zero]

theorem exp1_Ici {p : ℝ} (hp : 0 ≤ p) : expMeasure 1 (Ici p) = ENNReal.ofReal (exp (-p)) := by
  have h0 : 0 ≤ 1 - exp (-p) := by have := exp_le_one_iff.2 (neg_nonpos.2 hp); linarith
  rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, exp1_Iio_eq,
    ← ofReal_cdf, cdf_expMeasure_eq one_pos, if_pos hp, one_mul, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ h0]
  ring_nf

theorem cdf_expCap (r z : ℝ) :
    cdf (expCap r) z = if r ≤ z then 1 else if 0 ≤ z then 1 - exp (-z) else 0 := by
  rw [cdf_eq_real, measureReal_def, expCap, Measure.map_apply (by fun_prop) measurableSet_Iic]
  split_ifs with h1 h2
  · have : (fun x => min x r) ⁻¹' Iic z = univ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (min_le_right x r).trans h1
    rw [this, measure_univ]; rfl
  · have : (fun x => min x r) ⁻¹' Iic z = Iic z := by
      ext x; simp only [mem_preimage, mem_Iic, min_le_iff]; constructor
      · rintro (h | h); exact h; exact absurd h h1
      · exact Or.inl
    rw [this, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos, if_pos h2, one_mul]
  · have : (fun x => min x r) ⁻¹' Iic z = Iic z := by
      ext x; simp only [mem_preimage, mem_Iic, min_le_iff]; constructor
      · rintro (h | h); exact h; exact absurd h h1
      · exact Or.inl
    rw [this, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos, if_neg h2]

theorem expCap_Ici {r p : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) :
    expCap r (Ici p) = ENNReal.ofReal (exp (-p)) := by
  rw [expCap, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have : (fun x => min x r) ⁻¹' Ici p = Ici p := by
    ext x; simp only [mem_preimage, mem_Ici, le_min_iff]; exact ⟨fun h => h.1, fun h => ⟨h, hpr⟩⟩
  rw [this, exp1_Ici hp]

theorem survival_expCap {r p : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) :
    survival (expCap r) p = exp (-p) := by
  rw [survival, expCap_Ici hp hpr, ENNReal.toReal_ofReal (exp_pos _).le]

theorem expCap_Ioi {r : ℝ} : expCap r (Ioi r) = 0 := by
  rw [expCap, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have : (fun x => min x r) ⁻¹' Ioi r = ∅ := by
    ext x; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
    exact min_le_right x r
  rw [this, measure_empty]

theorem expCap_Iio {r : ℝ} (hr : 0 ≤ r) : expCap r (Iio 0) = 0 := by
  rw [expCap, Measure.map_apply (by fun_prop) measurableSet_Iio]
  have : (fun x => min x r) ⁻¹' Iio 0 = Iio 0 := by
    ext x; simp only [mem_preimage, mem_Iio, min_lt_iff]
    exact ⟨fun h => h.elim id fun h' => absurd h' (not_lt.2 hr), Or.inl⟩
  rw [this]
  refine le_antisymm ?_ bot_le
  calc expMeasure 1 (Iio 0) ≤ expMeasure 1 (Iic 0) := measure_mono Iio_subset_Iic_self
    _ = 0 := by rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, if_pos le_rfl]; simp

theorem expCap_singleton {r z : ℝ} (hz : z ≠ r) : expCap r {z} = 0 := by
  rw [expCap, Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  rcases lt_or_gt_of_ne hz with h | h
  · have : (fun x => min x r) ⁻¹' {z} = {z} := by
      ext x; simp only [mem_preimage, mem_singleton_iff]; constructor
      · intro hx; rcases min_choice x r with h' | h'
        · rw [h'] at hx; exact hx
        · rw [h'] at hx; exact absurd hx.symm (ne_of_lt h)
      · intro hx; rw [hx]; exact min_eq_left h.le
    rw [this, exp1_singleton]
  · have : (fun x => min x r) ⁻¹' {z} = ∅ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hx; have := min_le_right x r; linarith
    rw [this, measure_empty]


theorem expCap_compl {r : ℝ} (hr : 0 ≤ r) : expCap r (Icc 0 r)ᶜ = 0 := by
  have : (Icc 0 r)ᶜ = Iio 0 ∪ Ioi r := by
    ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  rw [this]; exact measure_union_null (expCap_Iio hr) expCap_Ioi

theorem cdf_expCap_lt {r a b : ℝ} (ha : 0 ≤ a) (har : a < r) (hab : a < b) :
    cdf (expCap r) a < cdf (expCap r) b := by
  rw [cdf_expCap, cdf_expCap, if_neg (not_le.2 har), if_pos ha]
  split_ifs with h1 h2
  · linarith [exp_pos (-a)]
  · have := exp_lt_exp.2 (show -b < -a by linarith); linarith
  · exact absurd (ha.trans hab.le) h2

theorem cdf_expCap_lt_one {r a : ℝ} (har : a < r) : cdf (expCap r) a < 1 := by
  rw [cdf_expCap, if_neg (not_le.2 har)]
  split_ifs
  · linarith [exp_pos (-a)]
  · norm_num

theorem cdf_expCap_top {r z : ℝ} (hz : r ≤ z) : cdf (expCap r) z = 1 := by
  rw [cdf_expCap, if_pos hz]

theorem support_expCap {r : ℝ} (hr : 0 < r) : (expCap r).support = Icc 0 r := by
  apply Subset.antisymm
  · exact Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.2 (expCap_compl hr.le))
  intro z hz
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  rw [Real.ball_eq_Ioo] at hball
  rcases hz.2.lt_or_eq with hzr | hzr
  · set b := min (z + ε / 2) r
    have hzb : z < b := lt_min (by linarith) hzr
    have hsub : Ioc z b ⊆ U := fun y hy => hball ⟨by linarith [hy.1], by
      linarith [hy.2, min_le_left (z + ε / 2) r]⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_Ioc_cdf, ENNReal.ofReal_pos]
    linarith [cdf_expCap_lt hz.1 hzr hzb]
  · have hsub : Ioc (z - ε / 2) z ⊆ U := fun y hy => hball ⟨by linarith [hy.1], by
      linarith [hy.2]⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_Ioc_cdf, ENNReal.ofReal_pos, cdf_expCap_top hzr.ge]
    linarith [cdf_expCap_lt_one (r := r) (a := z - ε / 2) (by linarith)]

theorem hasDerivAt_one_sub_exp_neg (z : ℝ) :
    HasDerivAt (fun y => 1 - exp (-y)) (exp (-z)) z := by
  have := ((hasDerivAt_neg z).exp).const_sub 1
  simpa using this

theorem cdf_expCap_eventually {r z : ℝ} (hz : 0 ≤ z) (hzr : z < r) :
    cdf (expCap r) =ᶠ[𝓝[≥] z] fun y => 1 - exp (-y) := by
  filter_upwards [Ico_mem_nhdsGE hzr] with y hy
  rw [cdf_expCap, if_neg (not_le.2 hy.2), if_pos (hz.trans hy.1)]

theorem density_expCap {r z : ℝ} (hr : 0 < r) :
    density (expCap r) z = if 0 ≤ z ∧ z < r then exp (-z) else 0 := by
  unfold density
  split_ifs with h
  · have hz : cdf (expCap r) z = 1 - exp (-z) := by
      rw [cdf_expCap, if_neg (not_le.2 h.2), if_pos h.1]
    exact ((hasDerivAt_one_sub_exp_neg z).hasDerivWithinAt.congr_of_eventuallyEq
      (cdf_expCap_eventually h.1 h.2) hz).derivWithin (uniqueDiffWithinAt_Ici z)
  · rcases not_and_or.1 h with h1 | h1
    · have h1' := not_le.1 h1
      have heq : cdf (expCap r) =ᶠ[𝓝[≥] z] fun _ => (0:ℝ) := by
        filter_upwards [Ico_mem_nhdsGE h1'] with y hy
        rw [cdf_expCap, if_neg (by linarith [hy.2] : ¬ r ≤ y), if_neg (not_le.2 hy.2)]
      have hz : cdf (expCap r) z = 0 := by
        rw [cdf_expCap, if_neg (by linarith : ¬ r ≤ z), if_neg h1]
      exact ((hasDerivWithinAt_const z (Ici z) (0:ℝ)).congr_of_eventuallyEq heq hz).derivWithin
        (uniqueDiffWithinAt_Ici z)
    · have h1' := not_lt.1 h1
      have heq : cdf (expCap r) =ᶠ[𝓝[≥] z] fun _ => (1:ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact cdf_expCap_top (h1'.trans hy)
      exact ((hasDerivWithinAt_const z (Ici z) (1:ℝ)).congr_of_eventuallyEq heq
        (cdf_expCap_top h1')).derivWithin (uniqueDiffWithinAt_Ici z)

theorem vv_expCap {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r) :
    virtualValue (expCap r) z = z - 1 := by
  unfold virtualValue
  rw [density_expCap hr, if_pos ⟨hz, hzr⟩, cdf_expCap, if_neg (not_le.2 hzr), if_pos hz]
  have := (exp_pos (-z)).ne'
  field_simp; ring

theorem vv_expCap_top {r : ℝ} : virtualValue (expCap r) r = r :=
  virtualValue_top _ (cdf_expCap_top le_rfl)

theorem vvDomain_expCap {r : ℝ} (hr : 0 < r) : vvDomain (expCap r) = Icc 0 r := by
  ext z
  simp only [vvDomain, Set.mem_ofPred_eq, support_expCap hr]
  constructor
  · exact fun h => h.1
  · intro hz
    refine ⟨hz, ?_⟩
    rcases hz.2.lt_or_eq with h | h
    · right; rw [density_expCap hr, if_pos ⟨hz.1, h⟩]; exact exp_pos _
    · left; exact cdf_expCap_top h.ge

theorem assumption23_expCap {r : ℝ} (hr : 0 < r) : Assumption23 (expCap r) where
  regular := by
    refine ⟨?_, ?_⟩
    · rw [vvDomain_expCap hr]
      intro a ha b hb hab
      rcases hb.2.lt_or_eq with hb' | hb'
      · rw [vv_expCap hr ha.1 (hab.trans_lt hb'), vv_expCap hr hb.1 hb']; linarith
      · rw [hb', vv_expCap_top]
        rcases ha.2.lt_or_eq with ha' | ha'
        · rw [vv_expCap hr ha.1 ha']; linarith [ha.2]
        · rw [ha', vv_expCap_top]
    · intro z hz hz'
      rw [vvDomain_expCap hr, ← support_expCap hr] at hz'
      exact absurd hz hz'
  support_ordConnected := by rw [support_expCap hr]; exact ordConnected_Icc
  atom_right := by
    intro z hz y hy
    by_contra hzr
    rw [support_expCap hr] at hy
    exact hz (expCap_singleton (by intro h; rw [h] at hzr; exact hzr hy.2))
  differentiable := by
    intro z hz
    rw [support_expCap hr, interior_Icc] at hz
    have heq : cdf (expCap r) =ᶠ[𝓝 z] fun y => 1 - exp (-y) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
      rw [cdf_expCap, if_neg (not_le.2 hy.2), if_pos hy.1.le]
    have hd := (hasDerivAt_one_sub_exp_neg z).congr_of_eventuallyEq heq
    rw [density_expCap hr, if_pos ⟨hz.1.le, hz.2⟩]
    exact ⟨⟨_, hd.hasDerivWithinAt⟩, hd.hasDerivWithinAt⟩
  density_rightContinuous := by
    intro z
    by_cases h : 0 ≤ z ∧ z < r
    · have heq : density (expCap r) =ᶠ[𝓝[≥] z] fun y => exp (-y) := by
        filter_upwards [Ico_mem_nhdsGE h.2] with y hy
        rw [density_expCap hr, if_pos ⟨h.1.trans hy.1, hy.2⟩]
      refine ((continuous_exp.comp continuous_neg).continuousWithinAt).congr_of_eventuallyEq heq ?_
      rw [density_expCap hr, if_pos h]; rfl
    · rcases not_and_or.1 h with h1 | h1
      · have heq : density (expCap r) =ᶠ[𝓝[≥] z] fun _ => (0:ℝ) := by
          filter_upwards [Ico_mem_nhdsGE (not_le.1 h1)] with y hy
          rw [density_expCap hr, if_neg (fun h' => absurd h'.1 (not_le.2 hy.2))]
        exact continuousWithinAt_const.congr_of_eventuallyEq heq (by
          rw [density_expCap hr, if_neg h])
      · have heq : density (expCap r) =ᶠ[𝓝[≥] z] fun _ => (0:ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [density_expCap hr, if_neg (fun h' => absurd h'.2 (not_lt.2 ((not_lt.1 h1).trans hy)))]
        exact continuousWithinAt_const.congr_of_eventuallyEq heq (by
          rw [density_expCap hr, if_neg h])
  nondegenerate := by
    rw [cdf_expCap, if_neg (not_le.2 hr), if_pos le_rfl]; simp

theorem isMHR_expCap {r : ℝ} (hr : 0 < r) : IsMHR (expCap r) := by
  have hc : ∀ z ∈ {z | z ∈ (expCap r).support ∧ cdf (expCap r) z < 1}, hazardRate (expCap r) z = 1 := by
    rintro z ⟨hz, hz1⟩
    rw [support_expCap hr] at hz
    have hzr : z < r := lt_of_le_of_ne hz.2 (fun h => by rw [h, cdf_expCap_top le_rfl] at hz1; exact lt_irrefl _ hz1)
    unfold hazardRate
    rw [density_expCap hr, if_pos ⟨hz.1, hzr⟩, cdf_expCap, if_neg (not_le.2 hzr), if_pos hz.1]
    have := (exp_pos (-z)).ne'
    field_simp; ring
  intro a ha b hb _
  rw [hc a ha, hc b hb]

theorem integral_pi_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) :
    ∫ w, g (w 0) ∂(Measure.pi fun _ : Fin 1 => μ) = ∫ x, g x ∂μ :=
  (measurePreserving_funUnique μ (Fin 1)).integral_comp' g

theorem ae_expCap {r : ℝ} (hr : 0 ≤ r) : ∀ᵐ x ∂(expCap r), x ∈ Icc 0 r :=
  mem_ae_iff.2 (expCap_compl hr)

theorem secondBest_expCap {r : ℝ} (hr : 1 ≤ r) : secondBest (expCap r) 1 = exp (-1) := by
  have hr0 : 0 < r := by linarith
  have h1 : secondBest (expCap r) 1 = ∫ x, max (virtualValue (expCap r) x) 0 ∂(expCap r) := by
    rw [secondBest, ← integral_pi_one]
    congr 1; funext w
    rw [ciSup_unique]; rfl
  rw [h1]
  have h2 : (fun x => max (virtualValue (expCap r) x) 0) =ᵐ[expCap r]
      (Ici 1).indicator (virtualValue (expCap r)) := by
    filter_upwards [ae_expCap hr0.le] with x hx
    rcases hx.2.lt_or_eq with hxr | hxr
    · rw [vv_expCap hr0 hx.1 hxr]
      by_cases hx1 : 1 ≤ x
      · rw [indicator_of_mem (mem_Ici.2 hx1), vv_expCap hr0 hx.1 hxr]; exact max_eq_left (by linarith)
      · rw [indicator_of_notMem (fun h => hx1 (mem_Ici.1 h))]
        exact max_eq_right (by linarith [not_le.1 hx1])
    · rw [hxr, vv_expCap_top, indicator_of_mem (mem_Ici.2 hr), vv_expCap_top]
      exact max_eq_left (by linarith)
  rw [integral_congr_ae h2, integral_indicator measurableSet_Ici]
  have h1s : (1 : ℝ) ∈ (expCap r).support := by rw [support_expCap hr0]; exact ⟨zero_le_one, hr⟩
  rw [(revenue_identity (expCap r) (assumption23_expCap hr0) expCap_Ioi h1s).2,
    survival_expCap zero_le_one hr, one_mul]

theorem firstBest_expCap {r : ℝ} (hr : 0 < r) : firstBest (expCap r) 1 = 1 - exp (-r) := by
  have h1 : firstBest (expCap r) 1 = ∫ x, max x 0 ∂(expCap r) := by
    rw [firstBest, ← integral_pi_one]
    congr 1; funext w
    rw [ciSup_unique]; rfl
  rw [h1]
  have h0s : (0 : ℝ) ∈ (expCap r).support := by rw [support_expCap hr]; exact ⟨le_rfl, hr.le⟩
  obtain ⟨hint, hval⟩ := revenue_identity (expCap r) (assumption23_expCap hr) expCap_Ioi h0s
  have hres : (expCap r).restrict (Ici 0) = expCap r := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ae_expCap hr.le] with x hx using hx.1
  rw [IntegrableOn, hres] at hint
  rw [hres, zero_mul] at hval
  have h2 : (fun x => max x 0) =ᵐ[expCap r]
      fun x => virtualValue (expCap r) x + (Iio r).indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [ae_expCap hr.le] with x hx
    rw [max_eq_left hx.1]
    rcases hx.2.lt_or_eq with hxr | hxr
    · rw [vv_expCap hr hx.1 hxr, indicator_of_mem (mem_Iio.2 hxr)]; ring
    · rw [hxr, vv_expCap_top, indicator_of_notMem (show r ∉ Iio r from lt_irrefl r)]; ring
  rw [integral_congr_ae h2, integral_add hint
    ((integrable_const (1:ℝ)).indicator measurableSet_Iio), hval, zero_add,
    integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one]
  have : (expCap r).real (Iio r) = 1 - exp (-r) := by
    rw [measureReal_def, ← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici,
      expCap_Ici hr.le le_rfl, ENNReal.toReal_sub_of_le (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (exp_le_one_iff.2 (by linarith)))
        ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (exp_pos _).le]
  exact this

/-- The one-agent, one-outcome instance with reward `r` and contribution law `expCap r`. -/
noncomputable def expInst (r : ℝ) (hr : 0 < r) : Instance 1 1 where
  lam := fun _ => r
  lam_nonneg := fun _ => hr.le
  rho := fun _ _ => 1
  rho_nonneg := fun _ _ => zero_le_one
  rho_sum := fun _ => by simp
  G := fun _ => (expCap r).map fun w => r - w
  G_prob := fun _ => Measure.isProbabilityMeasure_map (by fun_prop)
  G_nonneg := fun _ => by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    have : (fun w => r - w) ⁻¹' Iio 0 = Ioi r := by
      ext w; simp only [mem_preimage, mem_Iio, mem_Ioi, sub_neg]
    rw [this]; exact expCap_Ioi

theorem reward_expInst {r : ℝ} (hr : 0 < r) (i : Fin 1) : reward (expInst r hr) i = r := by
  simp [reward, gamma, expInst]

theorem contribLaw_expInst {r : ℝ} (hr : 0 < r) (i : Fin 1) :
    contribLaw (expInst r hr) i = expCap r := by
  rw [contribLaw, reward_expInst]
  simp only [expInst]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun c => r - c) ∘ fun w => r - w) = id := by funext w; simp
  rw [this, Measure.map_id]

theorem anySet_prob_le {r x : ℝ} (hr : 4 ≤ r) :
    x * ((Measure.pi fun _ : Fin 1 => expCap r) (anySet (fun _ => expCap r) x)).toReal ≤
      exp (-2) := by
  have hr0 : 0 < r := by linarith
  set P := ((Measure.pi fun _ : Fin 1 => expCap r) (anySet (fun _ => expCap r) x)).toReal
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hmono : ∀ z, anySet (n := 1) (fun _ => expCap r) x ⊆ {w : Fin 1 → ℝ | ∃ i, z ≤ w i} →
      P ≤ survival (expCap r) z := by
    intro z hz
    have := prob_exists_ge (n := 1) (expCap r) z
    rw [pow_one, sub_sub_cancel] at this
    rw [← this]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hz)
  rcases le_or_gt x 0 with hx | hx
  · nlinarith [exp_pos (-2)]
  rcases le_or_gt (x + 1) r with hx1 | hx1
  · have hP : P ≤ exp (-(x + 1)) := by
      rw [← survival_expCap (by linarith) hx1]
      apply hmono
      rintro w ⟨i, hw, hxw⟩
      refine ⟨i, ?_⟩
      rw [vvDomain_expCap hr0] at hw
      rcases hw.2.lt_or_eq with h | h
      · rw [vv_expCap hr0 hw.1 h] at hxw; linarith
      · rw [h]; exact hx1
    have hexp : x ≤ exp (x - 1) := by linarith [add_one_le_exp (x - 1)]
    have heq : exp (-(x + 1)) = exp (-2) / exp (x - 1) := by
      rw [← exp_sub]; ring_nf
    calc x * P ≤ x * exp (-(x + 1)) := mul_le_mul_of_nonneg_left hP hx.le
      _ = exp (-2) * (x / exp (x - 1)) := by rw [heq]; ring
      _ ≤ exp (-2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          rw [div_le_one (exp_pos _)]; exact hexp
      _ = exp (-2) := mul_one _
  · rcases le_or_gt x r with hxr | hxr
    · have hP : P ≤ exp (-r) := by
        rw [← survival_expCap hr0.le le_rfl]
        apply hmono
        rintro w ⟨i, hw, hxw⟩
        refine ⟨i, ?_⟩
        rw [vvDomain_expCap hr0] at hw
        rcases hw.2.lt_or_eq with h | h
        · rw [vv_expCap hr0 hw.1 h] at hxw; linarith
        · rw [h]
      have hq : r ≤ exp (r - 2) := by
        have := quadratic_le_exp_of_nonneg (show 0 ≤ r - 2 by linarith)
        nlinarith
      have heq : exp (-r) = exp (-2) / exp (r - 2) := by rw [← exp_sub]; ring_nf
      calc x * P ≤ r * exp (-r) := mul_le_mul hxr hP hP0 hr0.le
        _ = exp (-2) * (r / exp (r - 2)) := by rw [heq]; ring
        _ ≤ exp (-2) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
            rw [div_le_one (exp_pos _)]; exact hq
        _ = exp (-2) := mul_one _
    · have hP : P ≤ 0 := by
        have h := hmono x (by
          rintro w ⟨i, hw, hxw⟩
          exact ⟨i, hxw.trans (virtualValue_le _ _)⟩)
        have hS : survival (expCap r) x = 0 := by
          rw [survival]
          have : expCap r (Ici x) = 0 :=
            measure_mono_null (fun y hy => lt_of_lt_of_le hxr (mem_Ici.1 hy)) expCap_Ioi
          rw [this, ENNReal.toReal_zero]
        linarith
      have : P = 0 := le_antisymm hP hP0
      rw [this, mul_zero]; exact (exp_pos _).le

theorem utility_expInst {r : ℝ} (hr : 4 ≤ r) (t : Fin 1 → ℝ) :
    principalUtility (expInst r (by linarith)) t ≤ exp (-2) := by
  have hr0 : 0 < r := by linarith
  rw [utility_uniform (expInst r hr0) r (payment (expInst r hr0) t 0) t (reward_expInst hr0)
    (fun i => by rw [Subsingleton.elim i 0])]
  have hc : contribLaw (expInst r hr0) = fun _ => expCap r := funext (contribLaw_expInst hr0)
  rw [hc]
  exact anySet_prob_le hr

theorem optimalPayoff_expInst {r : ℝ} (hr : 4 ≤ r) :
    0 ≤ optimalPayoff (expInst r (by linarith)) ∧
      optimalPayoff (expInst r (by linarith)) ≤ exp (-2) := by
  have hr0 : 0 < r := by linarith
  have h0 : IsContract (0 : Fin 1 → ℝ) := fun _ => le_rfl
  constructor
  · refine le_trans ?_ (utility_le_optimalPayoff (expInst r hr0) (expCap r) r one_pos
      (reward_expInst hr0) (contribLaw_expInst hr0) 0 h0)
    rw [utility_uniform (expInst r hr0) r 0 0 (reward_expInst hr0)
      (fun i => by simp [payment])]
    exact mul_nonneg (by linarith) ENNReal.toReal_nonneg
  · refine csSup_le ⟨_, 0, h0, rfl⟩ ?_
    rintro _ ⟨t, _, rfl⟩
    exact utility_expInst hr t

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology Real

namespace CMDAux

/-- The single-agent second-best benchmark is the revenue of a posted price `p ∈ [0, r]`
(or zero). -/
theorem secondBest_one_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hμr : μ (Ioi r) = 0) :
    ∫ x, max (virtualValue μ x) 0 ∂μ = 0 ∨
      ∃ p, 0 ≤ p ∧ p ≤ r ∧ ∫ x, max (virtualValue μ x) 0 ∂μ = p * survival μ p := by
  have hvv : ∀ᵐ w ∂μ, w ∈ vvDomain μ := by
    rw [ae_iff]; exact ae_vvDomain μ hμ hμr
  by_cases hA : ∃ a ∈ vvDomain μ, 0 ≤ virtualValue μ a
  · right
    set A := {a | a ∈ vvDomain μ ∧ 0 ≤ virtualValue μ a} with hAdef
    have hne : A.Nonempty := by obtain ⟨a, h1, h2⟩ := hA; exact ⟨a, h1, h2⟩
    have hA0 : ∀ a ∈ A, 0 ≤ a := fun a ha => ha.2.trans (virtualValue_le μ a)
    have hbdd : BddBelow A := ⟨0, hA0⟩
    set p := sInf A with hpdef
    have hp0 : 0 ≤ p := le_csInf hne hA0
    have hpr : p ≤ r := by
      obtain ⟨a, ha⟩ := hne
      exact (csInf_le hbdd ha).trans (support_subset_Iic μ hμr ha.1.1)
    have hps : p ∈ μ.support := by
      have h1 : p ∈ closure A := csInf_mem_closure hne hbdd
      exact closure_minimal (fun a ha => ha.1.1) μ.isClosed_support h1
    have hpt : ∀ w ∈ vvDomain μ, (w ≠ p ∨ p ∈ A) →
        max (virtualValue μ w) 0 = (Ici p).indicator (virtualValue μ) w := by
      intro w hw hwp
      rcases lt_trichotomy w p with h | h | h
      · have hwA : w ∉ A := fun hwA => absurd (csInf_le hbdd hwA) (not_le.2 h)
        have : virtualValue μ w < 0 := by
          by_contra hc; exact hwA ⟨hw, not_lt.1 hc⟩
        rw [indicator_of_notMem (fun h' => absurd (mem_Ici.1 h') (not_le.2 h)),
          max_eq_right this.le]
      · have hpA : p ∈ A := hwp.resolve_left (fun h' => h' h)
        rw [h, indicator_of_mem (mem_Ici.2 le_rfl), max_eq_left hpA.2]
      · obtain ⟨a, ha, haw⟩ := exists_lt_of_csInf_lt hne h
        have := hμ.regular.1 ha.1 hw haw.le
        rw [indicator_of_mem (mem_Ici.2 h.le), max_eq_left (ha.2.trans this)]
    have hae : ∀ᵐ w ∂μ, w ≠ p ∨ p ∈ A := by
      by_cases hpA : p ∈ A
      · exact Eventually.of_forall fun _ => Or.inr hpA
      · have h0 : μ {p} = 0 := by
          by_contra hc
          have hup := hμ.atom_right p hc
          obtain ⟨a, ha⟩ := hne
          have hap : a = p := le_antisymm (hup a ha.1.1) (csInf_le hbdd ha)
          exact hpA (hap ▸ ha)
        have : ∀ᵐ w ∂μ, w ≠ p := by
          rw [ae_iff]; simpa using h0
        filter_upwards [this] with w hw using Or.inl hw
    have heq : (fun w => max (virtualValue μ w) 0) =ᵐ[μ] (Ici p).indicator (virtualValue μ) := by
      filter_upwards [hvv, hae] with w hw hw2 using hpt w hw hw2
    refine ⟨p, hp0, hpr, ?_⟩
    rw [integral_congr_ae heq, integral_indicator measurableSet_Ici]
    exact (revenue_identity μ hμ hμr hps).2
  · left
    have heq : (fun w => max (virtualValue μ w) 0) =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [hvv] with w hw
      exact max_eq_right (not_le.1 fun h => hA ⟨w, hw, h⟩).le
    rw [integral_congr_ae heq, integral_zero]

theorem podm_one {m : ℕ} (I : Instance 1 m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Assumption23 μ) (hmhr : IsMHR μ) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) :
    secondBest μ 1 ≤ Real.exp 1 * optimalPayoff I := by
  have hμr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I 0; rwa [hF, hr] at this
  have hlin : ∀ α : ℝ, α ∈ Icc (0:ℝ) 1 → principalUtility I (linearContract m α) ≤ optimalPayoff I :=
    fun α hα => utility_le_optimalPayoff I μ r one_pos hr hF _ (fun _ => hα.1)
  have hU0 : 0 ≤ optimalPayoff I := by
    have h := lemma_C_12_one I r μ hμ hmhr hr hF 1 ⟨zero_le_one, le_rfl⟩
    have h2 := hlin 1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, mul_zero, zero_mul] at h
    linarith
  have hsb : secondBest μ 1 = ∫ x, max (virtualValue μ x) 0 ∂μ := by
    rw [secondBest, ← integral_pi_one]
    congr 1; funext w
    rw [ciSup_unique]; rfl
  rw [hsb]
  have he := exp_pos 1
  rcases secondBest_one_eq μ hμ hμr with h | ⟨p, hp0, hpr, h⟩
  · rw [h]; positivity
  rw [h]
  rcases hp0.eq_or_lt with hp | hp
  · rw [← hp, zero_mul]; positivity
  have hr0 : 0 < r := hp.trans_le hpr
  set α := 1 - p / r with hα
  have hα01 : α ∈ Icc (0:ℝ) 1 := by
    constructor
    · rw [hα, sub_nonneg, div_le_one hr0]; exact hpr
    · rw [hα]; linarith [div_nonneg hp0 hr0.le]
  have hrα : r * (1 - α) = p := by rw [hα]; field_simp; ring
  have h1 := lemma_C_12_one I r μ hμ hmhr hr hF α hα01
  rw [hrα, pow_one, sub_sub_cancel] at h1
  have h2 := h1.trans (hlin α hα01)
  have : p * survival μ p = Real.exp 1 * (p * (survival μ p / Real.exp 1)) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h2 he.le

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner

theorem solution :
    ∀ {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      n = 1 → secondBest μ n ≤ Real.exp 1 * optimalPayoff I := by
  intro n m I r μ _ _ hμ hmhr hr hF h1
  subst h1
  exact CMDAux.podm_one I r μ hμ hmhr hr hF
