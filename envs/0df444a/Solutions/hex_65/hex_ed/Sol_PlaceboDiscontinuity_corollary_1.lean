-- Prove2me | solution 1 for PlaceboDiscontinuity.corollary_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:19:17.950893+00:00
-- url     : https://prove2.me/submissions/a73f8d2c-89c2-4507-9644-09b17c1e919b

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
namespace PDDCE
open PlaceboDiscontinuity
def bv (u : Bool) : ℝ := if u then 1 else 0
def sg (b : Bool) : ℝ := if b then 1 else -1
def enc (u : Bool) : Vec 1 := fun _ => bv u
noncomputable def dec (z : Vec 1) : Bool := decide ((1:ℝ)/2 < z 0)
lemma dec_enc (u : Bool) : dec (enc u) = u := by
  cases u <;> simp [dec, enc, bv] <;> norm_num
@[fun_prop] lemma measurable_bv : Measurable bv := measurable_from_top
@[fun_prop] lemma measurable_sg : Measurable sg := measurable_from_top
@[fun_prop] lemma measurable_enc : Measurable enc := measurable_from_top
@[fun_prop] lemma measurable_dec : Measurable dec := by
  apply measurable_to_bool
  have : dec ⁻¹' {true} = {z : Vec 1 | (1:ℝ)/2 < z 0} := by
    ext z; simp [dec]
  rw [this]
  exact measurableSet_lt measurable_const (measurable_pi_apply 0)
noncomputable def bm (θ : ℝ≥0) : Measure Bool := (PMF.bernoulli (min θ 1) (min_le_right _ _)).toMeasure
instance (θ : ℝ≥0) : IsProbabilityMeasure (bm θ) := by unfold bm; infer_instance
noncomputable def nz : Measure (Bool × Unit × Unit) := (bm (1/2)).prod (Measure.dirac ((), ()))
instance : IsProbabilityMeasure nz := by unfold nz; infer_instance
noncomputable def lawU (θ : ℝ≥0) : Kernel ℝ Bool :=
  Kernel.piecewise (measurableSet_singleton (0:ℝ)) (Kernel.const ℝ (bm θ))
    (Kernel.const ℝ (bm (1/2)))
instance (θ : ℝ≥0) : IsMarkovKernel (lawU θ) := by unfold lawU; infer_instance
lemma lawU_apply (θ : ℝ≥0) (d : ℝ) :
    lawU θ d = if d = 0 then bm θ else bm (1/2) := by
  simp [lawU, Kernel.piecewise_apply]
lemma dirac_ac_bm (θ : ℝ≥0) (h0 : 0 < θ) (h1 : θ < 1) (b : Bool) : Measure.dirac b ≪ bm θ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμ => ?_
  rw [Measure.dirac_apply' _ hs]
  rw [bm, PMF.toMeasure_apply_eq_zero_iff _ hs] at hμ
  have hb : b ∈ (PMF.bernoulli (min θ 1) (min_le_right _ _)).support := by
    rw [PMF.mem_support_iff, PMF.bernoulli_apply]
    have : min θ 1 = θ := min_eq_left h1.le
    cases b <;> simp [this, h0.ne', h1, ne_of_lt h1, tsub_eq_zero_iff_le, not_le.mpr h1]
  have : b ∉ s := fun hbs => (Set.disjoint_left.mp hμ) hb hbs
  simp [this]
lemma bm_ac_bm (θ θ' : ℝ≥0) (h0 : 0 < θ') (h1 : θ' < 1) : bm θ ≪ bm θ' := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμ => ?_
  have : s = ∅ := by
    ext b; simp only [mem_empty_iff_false, iff_false]
    intro hb
    have := dirac_ac_bm θ' h0 h1 b hμ
    simp [Measure.dirac_apply' _ hs, hb] at this
  simp [this]
noncomputable def M (θ : ℝ≥0) (h0 : 0 < θ) (h1 : θ < 1) :
    Model (Vec 1) Bool (Vec 1) Bool Unit Unit where
  dstar := 0
  Y a _ _ u η := a * bv u + sg η
  W _ _ _ u _ := enc u
  A d _ _ _ := if 0 ≤ d then 1 else 0
  Yr a _ u η := a * bv u + sg η
  measurable_Y a d := by fun_prop
  measurable_W a d := by fun_prop
  measurable_A d := measurable_const
  measurable_Yr a d := by fun_prop
  A_binary d z u η := by split_ifs <;> simp
  lawU := lawU θ
  zGivenDU := Kernel.deterministic (fun p : ℝ × Bool => enc p.2) (by fun_prop)
  uGivenDZ := Kernel.deterministic (fun p : ℝ × Vec 1 => dec p.2) (by fun_prop)
  noise := Kernel.const _ nz
  coherent d := by
    simp only [Kernel.deterministic_apply]
    have e1 : ∀ u : Bool, Measure.map (fun z : Vec 1 => (z, u)) (Measure.dirac (enc u)) =
        Measure.dirac (enc u, u) := fun u => Measure.map_dirac' (by fun_prop) _
    have e2 : ∀ z : Vec 1, Measure.map (fun u : Bool => (z, u)) (Measure.dirac (dec z)) =
        Measure.dirac (z, dec z) := fun z => Measure.map_dirac' (by fun_prop) _
    simp_rw [e1, e2]
    rw [Measure.bind_dirac_eq_map _ (by fun_prop), Measure.bind_dirac_eq_map _ (by fun_prop),
      Measure.bind_dirac_eq_map _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext u
    simp [dec_enc]
  bayes_ac d z := by
    simp only [Kernel.deterministic_apply, lawU_apply]
    split_ifs
    · exact dirac_ac_bm θ h0 h1 _
    · exact dirac_ac_bm _ (by norm_num) (by norm_num) _
noncomputable def oL (θ : ℝ≥0) (a : ℝ) : Measure (ℝ × Vec 1 × Vec 1 × ℝ) :=
  ((bm θ).prod (bm (1/2))).map fun x : Bool × Bool => (a * bv x.1 + sg x.2, enc x.1, enc x.1, a)
instance (θ : ℝ≥0) (a : ℝ) : IsProbabilityMeasure (oL θ a) := by
  unfold oL; exact Measure.isProbabilityMeasure_map (by fun_prop)
noncomputable def O (θ : ℝ≥0) : Design 1 where
  dstar := 0
  fD := (Icc (-1:ℝ) 1).indicator fun _ => 1/2
  obs := Kernel.piecewise (measurableSet_singleton (0:ℝ)) (Kernel.const ℝ (oL θ 1))
    (Kernel.piecewise (measurableSet_Ioi (a := (0:ℝ))) (Kernel.const ℝ (oL (1/2) 1)) (Kernel.const ℝ (oL (1/2) 0)))
  fD_measurable := (measurable_const.indicator measurableSet_Icc)
  fD_nonneg d := by
    simp only [indicator]; split_ifs <;> norm_num
  fD_total := by
    rw [show (fun d => ENNReal.ofReal ((Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)/2) d)) =
        (Icc (-1:ℝ) 1).indicator (fun _ => ENNReal.ofReal (1/2)) by
      funext d; simp only [indicator]; split_ifs <;> simp]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
lemma obs_apply (θ : ℝ≥0) (d : ℝ) :
    (O θ).obs d = if d = 0 then oL θ 1 else if 0 < d then oL (1/2) 1 else oL (1/2) 0 := by
  simp [O, Kernel.piecewise_apply]
noncomputable def Kk : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator fun _ => 1
noncomputable def hseq (n : ℕ) : ℝ := 1 / Real.sqrt ((n:ℝ) + 1)
noncomputable def hp : ℝ → Vec 1 → ℝ := fun _ w => max 0 (min 1 (w 0))
noncomputable def hm : ℝ → Vec 1 → ℝ := fun _ _ => 0
def gg : Side → ℝ → ℝ := fun _ _ => 0
def γγ : Side → Vec 1 := fun s => match s with | Side.plus => fun _ => 1 | Side.minus => fun _ => 0
end PDDCE
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
namespace PDDCE
open PlaceboDiscontinuity
lemma c1_bind_map {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure Bool)
    (κ : Bool → Measure β) (G : β → γ) (hG : Measurable G) :
    μ.bind (fun x => (κ x).map G) = (μ.bind κ).map G := by
  ext s hs
  rw [Measure.bind_apply hs (measurable_from_top).aemeasurable, Measure.map_apply hG hs,
    Measure.bind_apply (hG hs) (measurable_from_top).aemeasurable]
  congr 1; funext x; rw [Measure.map_apply hG hs]
lemma c1_nz : nz = (bm (1/2)).map (fun b => (b, (), ())) := by
  rw [nz, Measure.prod_dirac]
lemma c1_int_bm (θ : ℝ≥0) (f : Bool → ℝ) :
    ∫ b, f b ∂(bm θ) = (min θ 1 : ℝ) * f true + (1 - (min θ 1 : ℝ)) * f false := by
  rw [bm, PMF.integral_eq_sum]
  simp [PMF.bernoulli_apply, Fintype.sum_bool]
lemma c1_int_nz (f : Bool × Unit × Unit → ℝ) :
    ∫ η, f η ∂nz = (1/2) * f (true, (), ()) + (1/2) * f (false, (), ()) := by
  rw [c1_nz, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, c1_int_bm]
  norm_num
lemma c1_int_sg : ∫ η, sg η.1 ∂nz = 0 := by
  rw [c1_int_nz]; simp [sg]
instance c1_lawD_O_prob (θ' : ℝ≥0) : IsProbabilityMeasure (O θ').lawD :=
  ⟨by rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (O θ').fD_total⟩
instance c1_law_O_prob (θ' : ℝ≥0) : IsProbabilityMeasure (O θ').law := by
  unfold Design.law; infer_instance
section
variable (θ : ℝ≥0) (h0 : 0 < θ) (h1 : θ < 1)
@[simp] lemma c1_M_dstar : (M θ h0 h1).dstar = 0 := rfl
@[simp] lemma c1_M_Y : (M θ h0 h1).Y = fun a _ _ u η => a * bv u + sg η := rfl
@[simp] lemma c1_M_W : (M θ h0 h1).W = fun _ _ _ u _ => enc u := rfl
@[simp] lemma c1_M_A : (M θ h0 h1).A = fun d _ _ _ => if 0 ≤ d then 1 else 0 := rfl
@[simp] lemma c1_M_Yr : (M θ h0 h1).Yr = fun a _ u η => a * bv u + sg η := rfl
@[simp] lemma c1_M_lawU : (M θ h0 h1).lawU = lawU θ := rfl
@[simp] lemma c1_M_zGivenDU : (M θ h0 h1).zGivenDU =
    Kernel.deterministic (fun p : ℝ × Bool => enc p.2) (by fun_prop) := rfl
@[simp] lemma c1_M_noise : (M θ h0 h1).noise = Kernel.const _ nz := rfl
lemma c1_lawDU (d : ℝ) (u : Bool) :
    (M θ h0 h1).lawDU d u = nz.map (fun η => (enc u, η)) := by
  simp only [Model.lawDU, c1_M_zGivenDU, c1_M_noise, Kernel.deterministic_apply, Kernel.const_apply]
  rw [Measure.dirac_bind (Measurable.map_prodMk_left)]
instance c1_lawDU_prob (d : ℝ) (u : Bool) : IsProbabilityMeasure ((M θ h0 h1).lawDU d u) := by
  rw [c1_lawDU]; exact Measure.isProbabilityMeasure_map (by fun_prop)
lemma c1_lawD (d : ℝ) :
    (M θ h0 h1).lawD d = ((lawU θ d).prod nz).map (fun x => (x.1, enc x.1, x.2)) := by
  simp only [Model.lawD, c1_M_lawU, c1_M_zGivenDU, c1_M_noise, Kernel.deterministic_apply, Kernel.const_apply]
  have hm : ∀ u : Bool, Measurable fun z : Vec 1 => nz.map (fun η => (u, z, η)) := by
    intro u
    have : (fun z : Vec 1 => nz.map (fun η => (u, z, η))) =
        fun z => (nz.map (Prod.mk z)).map (Prod.mk u) := by
      funext z; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [this]
    exact (Measure.measurable_map _ (by fun_prop)).comp Measurable.map_prodMk_left
  simp_rw [Measure.dirac_bind (hm _)]
  have : (fun u : Bool => nz.map (fun η => (u, enc u, η))) =
      fun u => (nz.map (Prod.mk u)).map (fun x : Bool × (Bool × Unit × Unit) => (x.1, enc x.1, x.2)) := by
    funext u; rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [this, c1_bind_map _ _ _ (by fun_prop), Measure.prod_def]
instance c1_lawD_prob (d : ℝ) : IsProbabilityMeasure ((M θ h0 h1).lawD d) := by
  rw [c1_lawD]
  have : IsProbabilityMeasure (lawU θ d) := inferInstance
  exact Measure.isProbabilityMeasure_map (by fun_prop)
lemma c1_EY_DU (d : ℝ) (u : Bool) :
    (M θ h0 h1).EY_DU d u = (if 0 ≤ d then 1 else 0) * bv u := by
  simp only [Model.EY_DU]
  simp only [Model.Yof, Model.Aof, c1_M_Y, c1_M_A]
  rw [c1_lawDU, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_add (integrable_const _) (Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun η => by cases η.1 <;> simp [sg])), integral_const, c1_int_sg]
  simp
lemma c1_EYr_DU (a d : ℝ) (u : Bool) : (M θ h0 h1).EYr_DU a d u = a * bv u := by
  simp only [Model.EYr_DU]
  simp only [c1_M_Yr]
  rw [c1_lawDU, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_add (integrable_const _) (Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun η => by cases η.1 <;> simp [sg])), integral_const, c1_int_sg]
  simp
lemma c1_EA_D (d : ℝ) : (M θ h0 h1).EA_D d = if 0 ≤ d then 1 else 0 := by
  simp only [Model.EA_D, Model.Aof, c1_M_A]
  rw [integral_const]; simp [probReal_univ]
lemma c1_lawW_DU (d : ℝ) (u : Bool) : (M θ h0 h1).lawW_DU d u = Measure.dirac (enc u) := by
  simp only [Model.lawW_DU, Model.Wof, c1_M_W]
  rw [Measure.map_const]; simp
lemma c1_lawW_D (d : ℝ) : (M θ h0 h1).lawW_D d = (lawU θ d).map enc := by
  simp only [Model.lawW_D, Model.Wof, c1_M_W]
  rw [c1_lawD, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun p : Bool × Vec 1 × (Bool × Unit × Unit) => enc p.1) ∘
      (fun x : Bool × (Bool × Unit × Unit) => (x.1, enc x.1, x.2)) = enc ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod]
  simp
lemma c1_ne0 {d : ℝ} (hd : d ∈ Dnbhd (M θ h0 h1).dstar (1/2)) : d ≠ 0 := by
  simp only [c1_M_dstar, Dnbhd, Dminus, Dplus, mem_union, mem_Ioo] at hd
  rcases hd with h | h <;> linarith [h.1, h.2]
lemma c1_unit (μ : Measure Unit) [IsProbabilityMeasure μ] : μ = Measure.dirac () := by
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have : s = univ := Set.eq_univ_of_forall fun y => by rwa [Subsingleton.elim y x]
    subst this; simp
theorem ce_support : (M θ h0 h1).IsPlaceboSupport (1/2) univ :=
  ⟨MeasurableSet.univ, fun d _ u => by simp⟩
theorem ce_sharp : (M θ h0 h1).IsSharp (1/2) := by
  refine ⟨⟨fun d => if 0 ≤ d then 1 else 0, fun _ _ _ _ => rfl⟩, fun e he => ?_⟩
  simp only [c1_EA_D, c1_M_dstar]
  constructor
  · rw [if_neg]; linarith [he.1]
  · rw [if_pos]; linarith [he.1]
theorem ce_a1 : (M θ h0 h1).Assumption1 := by
  refine ⟨0, 1, ?_, ?_, by norm_num⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    simp only [c1_EA_D, c1_M_dstar]; rw [if_neg]; linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    simp only [c1_EA_D, c1_M_dstar]; rw [if_pos]; linarith
theorem ce_a2 : (M θ h0 h1).Assumption2 (1/2) univ := by
  refine ⟨fun d _ z _ u => ?_, ⟨fun _ => nz.map (fun η => η.2.1), fun d _ z _ u => ?_⟩, ?_, ?_⟩
  · rw [c1_lawDU, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [c1_M_noise, Kernel.const_apply]; rfl
  · simp only [c1_M_noise, Kernel.const_apply]
  · intro d hd
    have hd0 := c1_ne0 θ h0 h1 hd
    simp only [c1_M_lawU, c1_M_dstar, lawU_apply, hd0, if_false, if_true]
    exact ⟨bm_ac_bm _ _ h0 h1, bm_ac_bm _ _ (by norm_num) (by norm_num)⟩
  · refine ⟨fun d _ z _ u a _ => ae_of_all _ fun η => rfl,
      ⟨fun u _ => enc u, by fun_prop, fun d _ z _ u a _ => ae_of_all _ fun η => rfl⟩,
      ⟨fun d _ => if 0 ≤ d then 1 else 0, fun d => measurable_const,
        fun d _ z _ u => ae_of_all _ fun η => rfl⟩⟩
theorem ce_a3 : (M θ h0 h1).Assumption3 (1/2) := by
  intro d _ u
  have hP : IsProbabilityMeasure (((M θ h0 h1).lawD d).map (fun p => p.2.2.2.2)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [c1_unit (((M θ h0 h1).lawD d).map (fun p => p.2.2.2.2)), c1_lawDU,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.prod_dirac, c1_nz, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
lemma c1_bound (a : ℝ) (u b : Bool) : ‖a * bv u + sg b‖ ≤ |a| + 1 := by
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · cases u <;> simp [bv]
  · cases b <;> simp [sg]
theorem ce_a4 : (M θ h0 h1).Assumption4 (1/2) := by
  refine ⟨fun a _ u => ?_, fun a _ d _ u => ?_, ?_⟩
  · simp_rw [c1_EYr_DU]; exact continuousOn_const
  · simp only [c1_M_Yr]
    exact Integrable.of_bound (by fun_prop) (|a| + 1) (ae_of_all _ fun p => c1_bound _ _ _)
  · simp only [c1_M_Yr, c1_M_dstar]
    refine Integrable.of_bound (by fun_prop) 3 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    cases p.1 <;> cases p.2.2.1 <;> simp [bv, sg]
theorem ce_bp : (M θ h0 h1).IsBridgePlus (1/2) hp := by
  refine ⟨by unfold hp; fun_prop, ⟨1, fun t _ w => ?_⟩, fun d hd => ae_of_all _ fun u => ?_⟩
  · unfold hp
    rw [abs_le]; constructor
    · linarith [le_max_left (0:ℝ) (min 1 (w 0))]
    · exact max_le (by norm_num) (min_le_left _ _)
  · have hd' : 0 < d := by simpa [Dplus] using hd.1
    rw [c1_EY_DU, c1_lawW_DU, integral_dirac, if_pos hd'.le]
    cases u <;> simp [hp, enc, bv]
theorem ce_bm : (M θ h0 h1).IsBridgeMinus (1/2) hm := by
  refine ⟨by unfold hm; fun_prop, ⟨0, fun t _ w => by simp [hm]⟩, fun d hd => ae_of_all _ fun u => ?_⟩
  have hd' : d < 0 := by simpa [Dminus] using hd.2
  rw [c1_EY_DU, c1_lawW_DU, integral_dirac, if_neg (not_le.mpr hd')]
  simp [hm]
theorem ce_eq1 : Eq1AS (M θ h0 h1) (1/2) hp hm gg γγ := by
  refine ⟨fun d _ => ?_, fun d _ => ae_of_all _ fun w => by simp [hm, gg, γγ]⟩
  rw [c1_lawW_D, ae_map_iff measurable_enc.aemeasurable]
  · exact ae_of_all _ fun u => by cases u <;> simp [hp, gg, γγ, enc, bv, dotProduct]
  · exact measurableSet_eq_fun (by unfold hp; fun_prop) (by unfold gg γγ; fun_prop)
theorem ce_hW : (M θ h0 h1).PlaceboOutcomeAtCutoff (1/2) := by
  intro d _
  exact ae_of_all _ fun u => by rw [c1_lawW_DU, c1_lawW_DU]
theorem ce_gen : Generates (M θ h0 h1) (O θ) := by
  refine ⟨rfl, fun d => ?_⟩
  simp only [Model.Yof, Model.Wof, Model.Aof, c1_M_Y, c1_M_W, c1_M_A]
  rw [obs_apply, c1_lawD, Measure.map_map (by fun_prop) (by fun_prop), c1_nz,
    ← Measure.map_id (μ := lawU θ d), Measure.map_prod_map _ _ measurable_id (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [lawU_apply]
  by_cases hd : d = 0
  · subst hd; simp only [if_true, oL]; congr 1; funext x; simp
  · simp only [hd, if_false, oL]
    by_cases hp' : 0 < d
    · simp only [hp', if_true, if_pos hp'.le]; congr 1
    · simp only [hp', if_false, if_neg (show ¬ (0 ≤ d) from fun h => hp' (lt_of_le_of_ne h (Ne.symm hd)))]
      congr 1
theorem ce_tau0 : (M θ h0 h1).tau0 = (θ : ℝ) := by
  simp only [Model.tau0, c1_M_Yr, c1_M_dstar]
  have : ∀ p : Bool × Vec 1 × (Bool × Unit × Unit),
      (1 * bv p.1 + sg p.2.2.1 - (0 * bv p.1 + sg p.2.2.1)) = bv p.1 := fun p => by ring
  simp_rw [this]
  rw [c1_lawD, integral_map (by fun_prop) (by fun_prop)]
  rw [integral_fun_fst]
  simp only [probReal_univ, one_smul, lawU_apply, if_true]
  rw [c1_int_bm, min_eq_left (by exact_mod_cast h1.le : (θ:ℝ) ≤ 1)]
  simp [bv]
theorem ce_law (θ' : ℝ≥0) : (O θ).law = (O θ').law := by
  have hl : (O θ').lawD = (O θ).lawD := by simp only [Design.lawD, O]
  rw [Design.law, Design.law, hl]
  apply Measure.compProd_congr
  have hv : ∀ᵐ d ∂(volume : Measure ℝ), d ≠ 0 := by
    rw [ae_iff]; simp
  have : ∀ᵐ d ∂((O θ).lawD), d ≠ 0 := (withDensity_absolutelyContinuous _ _).ae_le hv
  filter_upwards [this] with d hd
  rw [obs_apply, obs_apply, if_neg hd, if_neg hd]
theorem ce_iid :
    IsIIDSample (Measure.infinitePi fun _ : ℕ => (O θ).law) (fun i ω => ω i) (O θ) := by
  refine ⟨inferInstance, fun i => measurable_pi_apply i, fun i => Measure.infinitePi_map_eval _ i, ?_⟩
  exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
end
end PDDCE
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
namespace PDDCE
open PlaceboDiscontinuity
noncomputable def c2a_F (a : ℝ) (x : Bool × Bool) : ℝ × Vec 1 × Vec 1 × ℝ :=
  (a * bv x.1 + sg x.2, enc x.1, enc x.1, a)
lemma c2a_F_meas (a : ℝ) : Measurable (c2a_F a) := measurable_of_countable _
lemma c2a_oL (θ : ℝ≥0) (a : ℝ) : oL θ a = ((bm θ).prod (bm (1/2))).map (c2a_F a) := rfl
lemma c2a_int (θ : ℝ≥0) (a : ℝ) (g : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) (hg : Measurable g) :
    ∫ y, g y ∂(oL θ a) = ∫ x, g (c2a_F a x) ∂((bm θ).prod (bm (1/2))) := by
  rw [c2a_oL, integral_map (c2a_F_meas a).aemeasurable hg.aestronglyMeasurable]
lemma c2a_integrable (θ : ℝ≥0) (a : ℝ) (g : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) (hg : Measurable g) :
    Integrable g (oL θ a) := by
  rw [c2a_oL, integrable_map_measure hg.aestronglyMeasurable (c2a_F_meas a).aemeasurable]
  exact Integrable.of_finite
lemma c2a_int_const (θ : ℝ≥0) (a : ℝ) (g : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) (hg : Measurable g)
    (c : ℝ) (h : ∀ x, g (c2a_F a x) = c) : ∫ y, g y ∂(oL θ a) = c := by
  rw [c2a_int θ a g hg]
  simp [h]
lemma c2a_int_le (θ : ℝ≥0) (a : ℝ) (g : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) (hg : Measurable g)
    (c : ℝ) (h : ∀ x, g (c2a_F a x) ≤ c) : ∫ y, g y ∂(oL θ a) ≤ c := by
  rw [c2a_int θ a g hg]
  calc ∫ x, g (c2a_F a x) ∂((bm θ).prod (bm (1/2))) ≤ ∫ _x, c ∂((bm θ).prod (bm (1/2))) :=
        integral_mono Integrable.of_finite (integrable_const c) h
    _ = c := by simp
lemma c2a_mean_bv : ∫ x, bv x.1 ∂((bm (1/2)).prod (bm (1/2))) = 1/2 := by
  rw [integral_fun_fst]
  simp only [probReal_univ, one_smul]
  rw [bm, PMF.integral_eq_sum]
  simp [PMF.bernoulli_apply, bv]
@[fun_prop] lemma c2a_meas_dot (γ : Vec 1) : Measurable fun v : Vec 1 => v ⬝ᵥ γ := by
  simp only [dotProduct]; fun_prop
lemma c2a_dstar (θ : ℝ≥0) : (O θ).dstar = 0 := rfl
def c2a_sa : Side → ℝ
  | Side.plus => 1
  | Side.minus => 0
lemma c2a_obs_pos (θ : ℝ≥0) {t : ℝ} (ht : 0 < t) : (O θ).obs t = oL (1/2) 1 := by
  rw [obs_apply, if_neg ht.ne', if_pos ht]
lemma c2a_obs_neg (θ : ℝ≥0) {t : ℝ} (ht : t < 0) : (O θ).obs t = oL (1/2) 0 := by
  rw [obs_apply, if_neg ht.ne, if_neg (not_lt.mpr ht.le)]
lemma c2a_obs_half (θ : ℝ≥0) (s : Side) {t : ℝ} (ht : t ∈ halfLine s) :
    (O θ).obs t = oL (1/2) (c2a_sa s) := by
  cases s
  · exact c2a_obs_pos θ ht
  · exact c2a_obs_neg θ ht
lemma c2a_obs_ne (θ : ℝ≥0) {d : ℝ} (hd : d ≠ 0) :
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ (O θ).obs d = oL (1/2) a := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨0, Or.inl rfl, c2a_obs_neg θ h⟩
  · exact ⟨1, Or.inr rfl, c2a_obs_pos θ h⟩
lemma c2a_half_ne {s : Side} {t : ℝ} (ht : t ∈ halfLine s) : t ≠ 0 := by
  cases s
  · exact (show (0:ℝ) < t from ht).ne'
  · exact (show t < 0 from ht).ne
lemma c2a_sideInt_half {s : Side} {ε t : ℝ} (ht : t ∈ sideInt s ε) : t ∈ halfLine s := by
  cases s
  · exact ht.1
  · exact ht.2
lemma c2a_muW (θ : ℝ≥0) (j : Fin 1) {t : ℝ} (ht : t ≠ 0) : (O θ).muW j t = 1/2 := by
  obtain ⟨a, -, ha⟩ := c2a_obs_ne θ ht
  simp only [Design.muW, Design.condE, c2a_dstar, zero_add, ha]
  rw [c2a_int _ _ (fun y => y.2.1 j) (by fun_prop)]
  simp only [c2a_F, enc]
  exact c2a_mean_bv
lemma c2a_muZ (θ : ℝ≥0) (j : Fin 1) {t : ℝ} (ht : t ≠ 0) : (O θ).muZ j t = 1/2 := by
  obtain ⟨a, -, ha⟩ := c2a_obs_ne θ ht
  simp only [Design.muZ, Design.condE, c2a_dstar, zero_add, ha]
  rw [c2a_int _ _ (fun y => y.2.2.1 j) (by fun_prop)]
  simp only [c2a_F, enc]
  exact c2a_mean_bv
lemma c2a_condE_half (θ : ℝ≥0) (s : Side) (f : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) {t : ℝ}
    (ht : t ∈ halfLine s) :
    (O θ).condE f ((O θ).dstar + t) = ∫ y, f y ∂(oL (1/2) (c2a_sa s)) := by
  simp only [Design.condE, c2a_dstar, zero_add, c2a_obs_half θ s ht]
lemma c2a_sideInt_mem (s : Side) : sideInt s 1 ∈ sideFilter s := by
  cases s
  · exact Ioo_mem_nhdsGT (by norm_num)
  · exact Ioo_mem_nhdsLT (by norm_num)
lemma c2a_hsl (s : Side) (f : ℝ → ℝ) (c : ℝ) (h : ∀ t ∈ sideInt s 1, f t = c) :
    HasSideLim s f :=
  ⟨c, tendsto_const_nhds.congr' (eventuallyEq_of_mem (c2a_sideInt_mem s)
    (fun t ht => (h t ht).symm))⟩
lemma c2a_hsl_half (s : Side) (f : ℝ → ℝ) (c : ℝ) (h : ∀ t ∈ halfLine s, f t = c) :
    HasSideLim s f :=
  c2a_hsl s f c (fun t ht => h t (c2a_sideInt_half ht))
lemma c2a_cdo {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ) (h : ∀ t ∈ S, f t = c) : ContDiffOn ℝ 3 f S :=
  contDiffOn_const.congr h
lemma c2a_con {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ) (h : ∀ t ∈ S, f t = c) : ContinuousOn f S :=
  continuousOn_const.congr h
lemma c2a_bdd {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ) (h : ∀ t ∈ S, f t = c) : BddOn f S :=
  ⟨|c|, fun t ht => by rw [h t ht]⟩
lemma c2a_away {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ) (hc : 0 < c) (h : ∀ t ∈ S, f t = c) :
    AwayFromZero f S :=
  ⟨c, hc, fun t ht => (h t ht).ge⟩
lemma c2a_pos_side {ε t : ℝ} (ht : t ∈ Ioo (0:ℝ) ε) : t ∈ halfLine Side.plus := ht.1
lemma c2a_neg_side {ε t : ℝ} (ht : t ∈ Ioo (-ε) (0:ℝ)) : t ∈ halfLine Side.minus := ht.2
noncomputable def c2a_pt : Side → ℝ
  | Side.plus => 1/4
  | Side.minus => -1/4
lemma c2a_pt_mem (s : Side) : c2a_pt s ∈ halfLine s := by
  cases s
  · show (0:ℝ) < 1/4; norm_num
  · show (-1/4:ℝ) < 0; norm_num
lemma c2a_side_con {f : ℝ → ℝ} (s : Side) (ε : ℝ) (h : ∀ t ∈ halfLine s, f t = f (c2a_pt s)) :
    ContinuousOn f (sideInt s ε) :=
  c2a_con (f (c2a_pt s)) (fun t ht => h t (c2a_sideInt_half ht))
lemma c2a_epsW_eq (θ : ℝ≥0) (j : Fin 1) {t : ℝ} (ht : t ≠ 0) (y : ℝ × Vec 1 × Vec 1 × ℝ) :
    (O θ).epsW j t y = y.2.1 j - 1/2 := by
  simp only [Design.epsW, c2a_muW θ j ht]
@[fun_prop] lemma c2a_meas_epsY (g : ℝ → ℝ) (γ : Vec 1) (t : ℝ) : Measurable (Design.epsY g γ t) := by
  unfold Design.epsY; fun_prop
@[fun_prop] lemma c2a_meas_epsW (θ : ℝ≥0) (j : Fin 1) (t : ℝ) : Measurable ((O θ).epsW j t) := by
  unfold Design.epsW; fun_prop
lemma c2a_epsY_F (s : Side) (t : ℝ) (x : Bool × Bool) :
    Design.epsY (gg s) (γγ s) t (c2a_F (c2a_sa s) x) = sg x.2 := by
  obtain ⟨u, b⟩ := x
  cases s <;> cases u <;> simp [c2a_F, Design.epsY, gg, γγ, enc, bv, c2a_sa, dotProduct]
lemma c2a_sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]
lemma c2a_bv_sq (u : Bool) : (bv u - 1/2) ^ 2 = 1/4 := by cases u <;> simp [bv] <;> norm_num
lemma c2a_sigma2Y (θ : ℝ≥0) (s : Side) {t : ℝ} (ht : t ∈ halfLine s) :
    (O θ).sigma2Y (gg s) (γγ s) t = 1 := by
  unfold Design.sigma2Y
  rw [c2a_condE_half θ s _ ht]
  refine c2a_int_const _ _ _ (by fun_prop) 1 (fun x => ?_)
  simp only [c2a_epsY_F, c2a_sg_sq]
lemma c2a_sigma2W (θ : ℝ≥0) (s : Side) (j : Fin 1) {t : ℝ} (ht : t ∈ halfLine s) :
    (O θ).sigma2W j t = 1/4 := by
  unfold Design.sigma2W
  rw [c2a_condE_half θ s _ ht]
  refine c2a_int_const _ _ _ (by fun_prop) (1/4) (fun x => ?_)
  rw [c2a_epsW_eq θ j (c2a_half_ne ht)]
  simp only [c2a_F, enc, c2a_bv_sq]
lemma c2a_sigma2Z (θ : ℝ≥0) (s : Side) (j : Fin 1) {t : ℝ} (ht : t ∈ halfLine s) :
    (O θ).sigma2Z j t = 1/4 := by
  unfold Design.sigma2Z
  rw [c2a_condE_half θ s _ ht, c2a_muZ θ j (c2a_half_ne ht)]
  refine c2a_int_const _ _ _ (by fun_prop) (1/4) (fun x => ?_)
  simp only [c2a_F, enc, c2a_bv_sq]
lemma c2a_fD (θ : ℝ≥0) {d : ℝ} (hd : d ∈ Dnbhd (O θ).dstar (1/2)) : (O θ).fD d = 1/2 := by
  have : d ∈ Icc (-1:ℝ) 1 := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [c2a_dstar] at h1 h2 <;>
      constructor <;> linarith
  show (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)/2) d = 1/2
  rw [indicator_of_mem this]
lemma c2a_mlt (a : ℝ) (f : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) (hf : Measurable f)
    (h : ∀ x, |f (c2a_F a x)| ≤ 1) :
    Integrable (fun y => |f y| ^ ((2:ℝ) + 1)) (oL (1/2) a) ∧
      ∫ y, |f y| ^ ((2:ℝ) + 1) ∂(oL (1/2) a) < 100 := by
  have hm : Measurable fun y => |f y| ^ ((2:ℝ) + 1) :=
    (continuous_abs.measurable.comp hf).pow_const _
  refine ⟨c2a_integrable _ _ _ hm, lt_of_le_of_lt (c2a_int_le _ _ _ hm 1
    (fun x => Real.rpow_le_one (abs_nonneg _) (h x) (by norm_num))) (by norm_num)⟩
lemma c2a_obs_side (θ : ℝ≥0) (s : Side) {ε t : ℝ} (ht : t ∈ sideInt s ε) :
    (O θ).obs ((O θ).dstar + t) = oL (1/2) (c2a_sa s) := by
  rw [c2a_dstar, zero_add]; exact c2a_obs_half θ s (c2a_sideInt_half ht)
section C2a
variable (θ : ℝ≥0)
lemma c2a_7a : (O θ).Assumption7a (1/2) gg := by
  have hp : ∀ {t : ℝ}, t ∈ Ioo (0:ℝ) (1/2) → t ∈ halfLine Side.plus := fun ht => ht.1
  have hm : ∀ {t : ℝ}, t ∈ Ioo (-(1/2):ℝ) 0 → t ∈ halfLine Side.minus := fun ht => ht.2
  refine ⟨⟨c2a_cdo 0 (fun t _ => rfl), c2a_bdd 0 (fun t _ => rfl)⟩,
    fun j => ⟨c2a_cdo _ (fun t ht => c2a_muW θ j (c2a_half_ne (hp ht))),
      c2a_bdd _ (fun t ht => c2a_muW θ j (c2a_half_ne (hp ht)))⟩,
    fun j => ⟨c2a_con _ (fun t ht => c2a_muZ θ j (c2a_half_ne (hp ht))),
      c2a_bdd _ (fun t ht => c2a_muZ θ j (c2a_half_ne (hp ht)))⟩,
    fun j k => ⟨c2a_con _ (fun t ht => c2a_condE_half θ Side.plus _ (hp ht)),
      c2a_bdd _ (fun t ht => c2a_condE_half θ Side.plus _ (hp ht))⟩,
    ⟨c2a_cdo _ (fun t ht => c2a_condE_half θ Side.minus _ (hm ht)),
      c2a_bdd _ (fun t ht => c2a_condE_half θ Side.minus _ (hm ht))⟩,
    fun j => ⟨c2a_cdo _ (fun t ht => c2a_muW θ j (c2a_half_ne (hm ht))),
      c2a_bdd _ (fun t ht => c2a_muW θ j (c2a_half_ne (hm ht)))⟩,
    fun j => ⟨c2a_con _ (fun t ht => c2a_muZ θ j (c2a_half_ne (hm ht))),
      c2a_bdd _ (fun t ht => c2a_muZ θ j (c2a_half_ne (hm ht)))⟩,
    fun j k => ⟨c2a_con _ (fun t ht => c2a_condE_half θ Side.minus _ (hm ht)),
      c2a_bdd _ (fun t ht => c2a_condE_half θ Side.minus _ (hm ht))⟩⟩
lemma c2a_7b : (O θ).Assumption7b (1/2) gg γγ := by
  intro s
  have hS : ∀ {t : ℝ}, t ∈ sideInt s (1/2) → t ∈ halfLine s := fun ht => c2a_sideInt_half ht
  have hpt := c2a_pt_mem s
  have key : ∀ t ∈ halfLine s, ∀ f : ℝ × Vec 1 × Vec 1 × ℝ → ℝ,
      (O θ).condE f ((O θ).dstar + t) = (O θ).condE f ((O θ).dstar + c2a_pt s) := by
    intro t ht f
    rw [c2a_condE_half θ s f ht, c2a_condE_half θ s f hpt]
  have hW : ∀ t ∈ halfLine s, ∀ j y, (O θ).epsW j t y = y.2.1 j - 1/2 :=
    fun t ht j y => c2a_epsW_eq θ j (c2a_half_ne ht) y
  refine ⟨⟨c2a_con 1 (fun t ht => c2a_sigma2Y θ s (hS ht)),
      c2a_away 1 one_pos (fun t ht => c2a_sigma2Y θ s (hS ht))⟩,
    fun j => ⟨c2a_con _ (fun t ht => c2a_sigma2W θ s j (hS ht)),
      c2a_away _ (by norm_num) (fun t ht => c2a_sigma2W θ s j (hS ht))⟩,
    fun j => ⟨c2a_con _ (fun t ht => c2a_sigma2Z θ s j (hS ht)),
      c2a_away _ (by norm_num) (fun t ht => c2a_sigma2Z θ s j (hS ht))⟩,
    fun k => c2a_side_con s _ (fun t ht => ?_),
    fun k l => c2a_side_con s _ (fun t ht => ?_),
    fun j k => c2a_side_con s _ (fun t ht => ?_),
    fun j => c2a_side_con s _ (fun t ht => ?_),
    fun k j => c2a_side_con s _ (fun t ht => ?_),
    fun j k => c2a_side_con s _ (fun t ht => ?_)⟩
  · exact key t ht _
  · exact key t ht _
  · simp only [Design.rhoYWZ, hW t ht, hW _ hpt]; exact key t ht _
  · simp only [Design.rhoYW, hW t ht, hW _ hpt]; exact key t ht _
  · simp only [Design.rhoZW, hW t ht, hW _ hpt]; exact key t ht _
  · simp only [Design.rhoWW, hW t ht, hW _ hpt]; exact key t ht _
lemma c2a_7c : (O θ).Assumption7c (1/2) :=
  ⟨c2a_bdd _ (fun d hd => c2a_fD θ hd), c2a_con _ (fun d hd => c2a_fD θ hd),
    fun d hd => by rw [c2a_fD θ hd]; norm_num⟩
lemma c2a_7d : (O θ).Assumption7d (1/2) gg γγ := by
  refine ⟨1, one_pos, 100, fun s t ht j => ?_⟩
  have hh := c2a_sideInt_half ht
  refine ⟨?_, ?_, ?_⟩ <;> unfold Design.MomentLt <;> rw [c2a_obs_side θ s ht]
  · refine c2a_mlt _ _ (by fun_prop) (fun x => ?_)
    rw [c2a_epsY_F]; cases x.2 <;> simp [sg]
  · refine c2a_mlt _ _ (by fun_prop) (fun x => ?_)
    rw [c2a_epsW_eq θ j (c2a_half_ne hh)]
    obtain ⟨u, b⟩ := x
    cases u <;> simp [c2a_F, enc, bv, abs_le] <;> norm_num
  · refine c2a_mlt _ _ (by fun_prop) (fun x => ?_)
    rw [c2a_epsY_F]
    obtain ⟨u, b⟩ := x
    cases u <;> cases b <;> simp [c2a_F, enc, bv, sg, c2a_sa]
theorem ce_a7 : (O θ).Assumption7 (1/2) gg γγ :=
  ⟨c2a_7a θ, c2a_7b θ, c2a_7c θ, c2a_7d θ⟩
lemma c2a_ne_of_nbhd {d : ℝ} (hd : d ∈ Dnbhd (O θ).dstar (1/2)) : d ≠ 0 := by
  rcases hd with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp only [c2a_dstar] at * <;> [exact h2.ne; exact h1.ne']
theorem ce_mi : (O θ).MeansIntegrable (1/2) := by
  intro d hd
  obtain ⟨a, -, ha⟩ := c2a_obs_ne θ (c2a_ne_of_nbhd θ hd)
  rw [ha]
  exact ⟨c2a_integrable _ _ _ (by fun_prop), fun j => c2a_integrable _ _ _ (by fun_prop),
    fun j => c2a_integrable _ _ _ (by fun_prop), fun j k => c2a_integrable _ _ _ (by fun_prop),
    fun j => c2a_integrable _ _ _ (by fun_prop)⟩
lemma c2a_ui (f : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ a : ℝ, (a = 0 ∨ a = 1) → ∀ x, |f (c2a_F a x)| ≤ 2) :
    (O θ).UIOn f (Dnbhd (O θ).dstar (1/2)) := by
  intro η hη
  refine ⟨2, fun d hd => ?_⟩
  obtain ⟨a, ha01, ha⟩ := c2a_obs_ne θ (c2a_ne_of_nbhd θ hd)
  rw [ha]
  have h0 : (oL (1/2) a) {y | 2 < |f y|} = 0 := by
    rw [c2a_oL, Measure.map_apply (c2a_F_meas a)
      (measurableSet_lt measurable_const (show Measurable fun y => |f y| from
        continuous_abs.measurable.comp hf))]
    have : c2a_F a ⁻¹' {y | 2 < |f y|} = ∅ := by
      ext x; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hb a ha01 x
    rw [this, measure_empty]
  rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  exact hη
lemma c2a_bv_le (u : Bool) : |bv u| ≤ 1 := by cases u <;> simp [bv]
theorem ce_ui : (O θ).DesignUI (1/2) := by
  refine ⟨c2a_ui θ _ (by fun_prop) ?_, fun j => c2a_ui θ _ (by fun_prop) ?_,
    fun j => c2a_ui θ _ (by fun_prop) ?_, fun j k => c2a_ui θ _ (by fun_prop) ?_,
    fun j => c2a_ui θ _ (by fun_prop) ?_⟩ <;>
  · rintro a (rfl | rfl) ⟨u, b⟩ <;> cases u <;> cases b <;> simp [c2a_F, enc, bv, sg] <;> norm_num
theorem ce_ml : (O θ).MeanLimits := by
  intro s
  have hc : ∀ f : ℝ × Vec 1 × Vec 1 × ℝ → ℝ, ∀ t ∈ sideInt s 1,
      (O θ).condE f ((O θ).dstar + t) = ∫ y, f y ∂(oL (1/2) (c2a_sa s)) :=
    fun f t ht => c2a_condE_half θ s f (c2a_sideInt_half ht)
  refine ⟨c2a_hsl s _ (1/2) (fun t ht => ?_), c2a_hsl s _ _ (fun t ht => hc _ t ht),
    fun j => c2a_hsl s _ _ (fun t ht => hc _ t ht), fun j => c2a_hsl s _ _ (fun t ht => hc _ t ht),
    fun j k => c2a_hsl s _ _ (fun t ht => hc _ t ht), fun j => c2a_hsl s _ _ (fun t ht => hc _ t ht)⟩
  have : t ∈ Icc (-1:ℝ) 1 := by
    cases s
    · exact ⟨by linarith [ht.1], ht.2.le⟩
    · exact ⟨ht.1.le, by linarith [ht.2]⟩
  show (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)/2) (0 + t) = 1/2
  rw [zero_add, indicator_of_mem this]
lemma c2a_iter_muW (j : Fin 1) (m : ℕ) {t : ℝ} (ht : t ≠ 0) :
    iteratedDeriv m ((O θ).muW j) t = if m = 0 then 1/2 else 0 := by
  have hfg : (O θ).muW j =ᶠ[𝓝 t] fun _ => (1/2:ℝ) :=
    eventually_of_mem (isOpen_ne.mem_nhds ht) (fun t' ht' => c2a_muW θ j ht')
  rw [hfg.iteratedDeriv_eq m, iteratedDeriv_const]
theorem ce_bl : (O θ).BiasLimits gg γγ := by
  refine ⟨fun s => ⟨fun m _ => c2a_hsl s _ (if m = 0 then (0:ℝ) else 0)
      (fun t _ => iteratedDeriv_const),
    fun j m _ => c2a_hsl s _ _ (fun t ht =>
      c2a_iter_muW θ j m (c2a_half_ne (c2a_sideInt_half ht)))⟩, fun c c' => ?_, fun c c' => ?_⟩
  · refine c2a_hsl Side.plus _ ((O θ).coordMoment (gg Side.plus) (γγ Side.plus) (coordP c)
      (coordP c') (c2a_pt Side.plus)) (fun t ht => ?_)
    have h1 := c2a_sideInt_half ht
    have h2 := c2a_pt_mem Side.plus
    have hW1 : ∀ j y, (O θ).epsW j t y = y.2.1 j - 1/2 :=
      fun j y => c2a_epsW_eq θ j (c2a_half_ne h1) y
    have hW2 : ∀ j y, (O θ).epsW j (c2a_pt Side.plus) y = y.2.1 j - 1/2 :=
      fun j y => c2a_epsW_eq θ j (c2a_half_ne h2) y
    simp only [Design.coordMoment, hW1, hW2]
    rw [c2a_condE_half θ _ _ h1, c2a_condE_half θ _ _ h2]
    rfl
  · refine c2a_hsl Side.minus _ ((O θ).coordMoment (gg Side.minus) (γγ Side.minus) (coordM c)
      (coordM c') (c2a_pt Side.minus)) (fun t ht => ?_)
    have h1 := c2a_sideInt_half ht
    have h2 := c2a_pt_mem Side.minus
    have hW1 : ∀ j y, (O θ).epsW j t y = y.2.1 j - 1/2 :=
      fun j y => c2a_epsW_eq θ j (c2a_half_ne h1) y
    have hW2 : ∀ j y, (O θ).epsW j (c2a_pt Side.minus) y = y.2.1 j - 1/2 :=
      fun j y => c2a_epsW_eq θ j (c2a_half_ne h2) y
    simp only [Design.coordMoment, hW1, hW2]
    rw [c2a_condE_half θ _ _ h1, c2a_condE_half θ _ _ h2]
    rfl
end C2a
end PDDCE
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
namespace PDDCE
open PlaceboDiscontinuity
lemma c2b_Kk_apply (u : ℝ) : Kk u = if u ∈ Icc (-1:ℝ) 1 then 1 else 0 := by
  simp [Kk, indicator]
theorem ce_a8 : Assumption8 Kk := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; rw [c2b_Kk_apply]; split_ifs <;> norm_num
  · intro u; rw [c2b_Kk_apply, c2b_Kk_apply]
    congr 1
    simp only [mem_Icc, propext (show (-1 ≤ -u ∧ -u ≤ 1) ↔ (-1 ≤ u ∧ u ≤ 1) by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)]
  · exact ⟨1, fun u => by rw [c2b_Kk_apply]; split_ifs <;> norm_num⟩
  · have : Kk =ᶠ[𝓝 0] fun _ => 1 := by
      filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num)]
        with u hu
      rw [c2b_Kk_apply, if_pos hu]
    exact (continuousAt_const.congr this.symm)
  · refine ⟨1, fun u hu => ?_⟩
    rw [c2b_Kk_apply, if_neg]
    rintro ⟨h1, h2⟩
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h] at hu; linarith
    · rw [abs_of_neg h] at hu; linarith
  · exact measurable_const.indicator measurableSet_Icc
theorem ce_hpos : ∀ n, 0 < hseq n := by
  intro n; unfold hseq; positivity
theorem ce_h0 : Tendsto hseq atTop (𝓝 0) := by
  unfold hseq
  have h1 : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simp only [one_div]
  exact h1.inv_tendsto_atTop
theorem ce_nh : Tendsto (fun n : ℕ => (n : ℝ) * hseq n) atTop atTop := by
  unfold hseq
  have h1 : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ) + 1) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  refine tendsto_atTop_mono (fun n => ?_) h1
  have hs : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((n:ℝ) + 1) ^ 2 = (n:ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [mul_one_div, le_div_iff₀ hs]
  nlinarith
lemma c2b_kgam_plus (k : ℕ) : kgam Kk Side.plus k 1 = 1 / ((k:ℝ) + 1) := by
  unfold kgam halfLine
  have : (fun u : ℝ => u ^ k * Kk u ^ 1) = (Icc (-1:ℝ) 1).indicator (fun u => u ^ k) := by
    funext u; rw [pow_one, c2b_Kk_apply]; simp only [indicator]; split_ifs <;> simp
  rw [this, setIntegral_indicator measurableSet_Icc]
  have hs : Ioi (0:ℝ) ∩ Icc (-1) 1 = Ioc 0 1 := by
    ext u; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]; constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
  rw [hs, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp
lemma c2b_kgam_minus (k : ℕ) : kgam Kk Side.minus k 1 = (-1) ^ k / ((k:ℝ) + 1) := by
  unfold kgam halfLine
  have : (fun u : ℝ => u ^ k * Kk u ^ 1) = (Icc (-1:ℝ) 1).indicator (fun u => u ^ k) := by
    funext u; rw [pow_one, c2b_Kk_apply]; simp only [indicator]; split_ifs <;> simp
  rw [this, setIntegral_indicator measurableSet_Icc]
  have hs : Iio (0:ℝ) ∩ Icc (-1) 1 = Ico (-1) 0 := by
    ext u; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h3⟩; exact ⟨h3, h1, by linarith⟩
  rw [hs, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_sub, pow_succ]
  ring
lemma c2b_dstar (θ : ℝ≥0) : (O θ).dstar = 0 := rfl
lemma c2b_fD (θ : ℝ≥0) : (O θ).fD = (Icc (-1:ℝ) 1).indicator fun _ => 1/2 := rfl
lemma c2b_sideFilter_ne (s : Side) : ∀ᶠ t in sideFilter s, t ≠ 0 ∧ t ∈ Ioo (-1:ℝ) 1 := by
  have hI : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  cases s
  · simp only [sideFilter]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with t ht h2
    exact ⟨ne_of_gt ht, h2⟩
  · simp only [sideFilter]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with t ht h2
    exact ⟨ne_of_lt ht, h2⟩
instance c2b_neBot (s : Side) : (sideFilter s).NeBot := by
  cases s <;> simp only [sideFilter] <;> infer_instance
lemma c2b_sideLim_of_eventually (s : Side) (f : ℝ → ℝ) (c : ℝ)
    (h : ∀ t, t ≠ 0 → t ∈ Ioo (-1:ℝ) 1 → f t = c) : sideLim s f = c := by
  unfold sideLim
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [c2b_sideFilter_ne s] with t ht
  exact (h t ht.1 ht.2).symm
lemma c2b_fSide (θ : ℝ≥0) (s : Side) : (O θ).fSide s = 1/2 := by
  unfold Design.fSide
  apply c2b_sideLim_of_eventually
  intro t _ ht
  rw [c2b_dstar, c2b_fD, zero_add, indicator_of_mem (Ioo_subset_Icc_self ht)]
lemma c2b_int_bm (f : Bool → ℝ) : ∫ b, f b ∂ bm (1/2) = (f true + f false) / 2 := by
  unfold bm
  rw [PMF.integral_eq_sum, Fintype.sum_bool, PMF.bernoulli_apply, PMF.bernoulli_apply]
  have : min (1/2 : ℝ≥0) 1 = 1/2 := min_eq_left (by norm_num)
  simp only [this, cond_true, cond_false, smul_eq_mul]
  have h2 : ((1:ℝ≥0) - 1/2 : ℝ≥0) = 1/2 := by
    rw [show (1:ℝ≥0) = 1/2 + 1/2 by norm_num]; simp
  rw [h2]
  simp; ring
lemma c2b_int_oL (a : ℝ) (f : Bool → ℝ) (g : ℝ × Vec 1 × Vec 1 × ℝ → ℝ) (hg : Continuous g)
    (hgf : ∀ x : Bool × Bool, g (a * bv x.1 + sg x.2, enc x.1, enc x.1, a) = f x.1) :
    ∫ y, g y ∂ oL (1/2) a = (f true + f false) / 2 := by
  unfold oL
  rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
  simp_rw [hgf]
  rw [integral_fun_fst, c2b_int_bm, probReal_univ, one_smul]
lemma c2b_obs_ne (θ : ℝ≥0) (t : ℝ) (ht : t ≠ 0) :
    (O θ).obs t = oL (1/2) (if 0 < t then 1 else 0) := by
  rw [obs_apply, if_neg ht]; split_ifs <;> rfl
lemma c2b_muW0 (θ : ℝ≥0) (s : Side) : (O θ).muW0 s = fun _ => 1/2 := by
  funext j
  unfold Design.muW0
  apply c2b_sideLim_of_eventually
  intro t ht _
  unfold Design.muW Design.condE
  rw [c2b_dstar, zero_add, c2b_obs_ne θ t ht]
  rw [c2b_int_oL _ bv _ (by fun_prop) (fun x => rfl)]
  simp [bv]
lemma c2b_muZ0 (θ : ℝ≥0) (s : Side) : (O θ).muZ0 s = fun _ => 1/2 := by
  funext j
  unfold Design.muZ0
  apply c2b_sideLim_of_eventually
  intro t ht _
  unfold Design.muZ Design.condE
  rw [c2b_dstar, zero_add, c2b_obs_ne θ t ht]
  rw [c2b_int_oL _ bv _ (by fun_prop) (fun x => rfl)]
  simp [bv]
lemma c2b_muZW0 (θ : ℝ≥0) (s : Side) : (O θ).muZW0 s = fun _ _ => 1/2 := by
  funext j k
  unfold Design.muZW0
  apply c2b_sideLim_of_eventually
  intro t ht _
  unfold Design.muZW Design.condE
  rw [c2b_dstar, zero_add, c2b_obs_ne θ t ht]
  rw [c2b_int_oL _ (fun u => bv u * bv u) _ (by fun_prop) (fun x => rfl)]
  simp [bv]
lemma c2b_muW0a (θ : ℝ≥0) (s : Side) (j : Fin 1) : (O θ).muW0 s j = 1/2 := by rw [c2b_muW0]
lemma c2b_muZ0a (θ : ℝ≥0) (s : Side) (j : Fin 1) : (O θ).muZ0 s j = 1/2 := by rw [c2b_muZ0]
lemma c2b_muZW0a (θ : ℝ≥0) (s : Side) (j k : Fin 1) : (O θ).muZW0 s j k = 1/2 := by rw [c2b_muZW0]
lemma c2b_re21 (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) : A.det =
    (Matrix.of ![![A (.inl 0) (.inl 0), A (.inl 0) (.inl 1), A (.inl 0) (.inr 0)],
      ![A (.inl 1) (.inl 0), A (.inl 1) (.inl 1), A (.inl 1) (.inr 0)],
      ![A (.inr 0) (.inl 0), A (.inr 0) (.inl 1), A (.inr 0) (.inr 0)]]).det := by
  rw [← det_reindex_self finSumFinEquiv A]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma c2b_re31 (A : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ) : A.det =
    (Matrix.of ![![A (.inl 0) (.inl 0), A (.inl 0) (.inl 1), A (.inl 0) (.inl 2), A (.inl 0) (.inr 0)],
      ![A (.inl 1) (.inl 0), A (.inl 1) (.inl 1), A (.inl 1) (.inl 2), A (.inl 1) (.inr 0)],
      ![A (.inl 2) (.inl 0), A (.inl 2) (.inl 1), A (.inl 2) (.inl 2), A (.inl 2) (.inr 0)],
      ![A (.inr 0) (.inl 0), A (.inr 0) (.inl 1), A (.inr 0) (.inl 2), A (.inr 0) (.inr 0)]]).det := by
  rw [← det_reindex_self finSumFinEquiv A]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem ce_inv2 (θ : ℝ≥0) : IsUnit ((O θ).Gamma2 Kk Side.plus).det := by
  rw [isUnit_iff_ne_zero, Design.Gamma2, det_smul, det_fin_three]
  simp [c2b_fSide, c2b_kgam_plus]
  norm_num
lemma c2b_G1 (θ : ℝ≥0) (s : Side) : IsUnit ((O θ).Gamma1 Kk s).det := by
  rw [isUnit_iff_ne_zero, Design.Gamma1, det_smul, det_fin_two]
  cases s <;> simp [c2b_fSide, c2b_kgam_plus, c2b_kgam_minus] <;> norm_num
lemma c2b_P1 (θ : ℝ≥0) (s : Side) : IsUnit ((O θ).Psi1 Kk s).det := by
  rw [isUnit_iff_ne_zero, Design.Psi1, det_smul, c2b_re21, det_fin_three]
  cases s <;> simp [c2b_fSide, c2b_kgam_plus, c2b_kgam_minus, c2b_muW0a, c2b_muZ0a, c2b_muZW0a, vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num
lemma c2b_P2 (θ : ℝ≥0) (s : Side) : IsUnit ((O θ).Psi2 Kk s).det := by
  rw [isUnit_iff_ne_zero, Design.Psi2, det_smul, c2b_re31, det_succ_row_zero]
  cases s <;> simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, c2b_fSide, c2b_kgam_plus, c2b_kgam_minus, c2b_muW0a, c2b_muZ0a, c2b_muZW0a, vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num
theorem ce_inv (θ : ℝ≥0) : ∀ s : Side, IsUnit ((O θ).Gamma1 Kk s).det ∧
    IsUnit ((O θ).Psi1 Kk s).det ∧ IsUnit ((O θ).Psi2 Kk s).det :=
  fun s => ⟨c2b_G1 θ s, c2b_P1 θ s, c2b_P2 θ s⟩
end PDDCE
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal
namespace PDDCE
open PlaceboDiscontinuity
theorem fin_convInProb_unique {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ) (a b : ℝ)
    (ha : ConvInProb P f a) (hb : ConvInProb P f b) : a = b := by
  by_contra hab
  have hδ : 0 < |a - b| / 2 := by
    have : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    linarith
  have hsum := (ha _ hδ).add (hb _ hδ)
  rw [add_zero] at hsum
  have hle : ∀ n, (1 : ℝ≥0∞) ≤ P {ω | |a - b| / 2 ≤ |f n ω - a|} +
      P {ω | |a - b| / 2 ≤ |f n ω - b|} := by
    intro n
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P ({ω | |a - b| / 2 ≤ |f n ω - a|} ∪ {ω | |a - b| / 2 ≤ |f n ω - b|}) := by
          apply measure_mono
          intro ω _
          by_contra h
          simp only [mem_union, mem_setOf_eq, not_or, not_le] at h
          have : |a - b| ≤ |f n ω - a| + |f n ω - b| := by
            calc |a - b| = |(f n ω - b) - (f n ω - a)| := by ring_nf
              _ ≤ |f n ω - b| + |f n ω - a| := abs_sub _ _
              _ = _ := add_comm _ _
          linarith [h.1, h.2]
      _ ≤ _ := measure_union_le _ _
  have := ge_of_tendsto hsum (Eventually.of_forall hle)
  simp at this
theorem fin_not_both_normal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℕ → Ω → ℝ) (c : ℕ → ℝ) (V V' : ℝ)
    (hT : ConvInDistNormal P T V) (hT' : ConvInDistNormal P (fun n ω => T n ω + c n) V')
    (hc : Tendsto c atTop atTop) : False := by
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, x ≠ 0 ∧ 1/2 < cdf (gaussianReal 0 V'.toNNReal) x := by
    have h := (tendsto_cdf_atTop (μ := gaussianReal 0 V'.toNNReal)).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
    obtain ⟨x, hx⟩ := (h.and (eventually_gt_atTop (0:ℝ))).exists
    exact ⟨x, hx.2.ne', hx.1⟩
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, y ≠ 0 ∧ cdf (gaussianReal 0 V.toNNReal) y < 1/4 := by
    have h := (tendsto_cdf_atBot (μ := gaussianReal 0 V.toNNReal)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
    obtain ⟨y, hy⟩ := (h.and (eventually_lt_atBot (0:ℝ))).exists
    exact ⟨y, hy.2.ne, hy.1⟩
  have h1 := hT'.2 x (Or.inr hx0)
  have h2 := hT.2 y (Or.inr hy0)
  have hle : ∀ᶠ n in atTop, (P {ω | T n ω + c n ≤ x}).toReal ≤ (P {ω | T n ω ≤ y}).toReal := by
    filter_upwards [hc.eventually_ge_atTop (x - y)] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hω
    simp only [mem_setOf_eq] at hω ⊢
    linarith
  have := le_of_tendsto_of_tendsto h1 h2 hle
  linarith
end PDDCE
open PlaceboDiscontinuity
namespace PDDCE
lemma fin_iid_transfer {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (O O' : Design q) (h : IsIIDSample P X O) (hl : O.law = O'.law) :
    IsIIDSample P X O' := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨a, b, fun i => (c i).trans hl, d⟩
lemma fin_h0 : (0 : ℝ≥0) < 1/2 := by norm_num
lemma fin_h1 : (1/2 : ℝ≥0) < 1 := by
  rw [show (1:ℝ≥0) = 2⁻¹ * 2 by norm_num]; norm_num
lemma fin_h0' : (0 : ℝ≥0) < 1/4 := by norm_num
lemma fin_h1' : (1/4 : ℝ≥0) < 1 := by
  have : (1/4 : ℝ≥0) < 1/2 := by norm_num
  exact this.trans fin_h1
lemma fin_tau (θ : ℝ≥0) (h0 : 0 < θ) (h1 : θ < 1) : (M θ h0 h1).tau0 = (θ : ℝ) := ce_tau0 θ h0 h1
end PDDCE
namespace PDDCE
lemma fin_rate : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ) * bwSeq 1 n) * (1/4 : ℝ)) atTop atTop := by
  refine Tendsto.atTop_mul_const (by norm_num) ?_
  refine Real.tendsto_sqrt_atTop.comp ?_
  have h : (fun n : ℕ => (n:ℝ) * bwSeq 1 n) =ᶠ[atTop] fun n : ℕ => (n:ℝ) ^ ((4:ℝ)/5) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0:ℝ) < n := by exact_mod_cast hn
    simp only [bwSeq, one_mul]
    rw [show (4:ℝ)/5 = 1 + (-(1/5)) by norm_num, Real.rpow_add hpos, Real.rpow_one]
  rw [tendsto_congr' h]
  exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
lemma fin_thm2cond (θ : ℝ≥0) (h0 : 0 < θ) (h1 : θ < 1) (P : Measure (ℕ → Obs 1))
    (hX : IsIIDSample P (fun i ω => ω i) (O θ)) :
    Thm2Conditions (M θ h0 h1) (O θ) P (fun i ω => ω i) (1/2) univ Kk 1 1 gg γγ where
  eps_pos := by norm_num
  support := ce_support θ h0 h1
  a1 := ce_a1 θ h0 h1
  a2 := ce_a2 θ h0 h1
  a3 := ce_a3 θ h0 h1
  a4 := ce_a4 θ h0 h1
  a5 := ⟨hp, hm, ce_bp θ h0 h1, ce_bm θ h0 h1, ce_eq1 θ h0 h1⟩
  a7 := ce_a7 θ
  a8 := ce_a8
  gen := ce_gen θ h0 h1
  ch_pos := by norm_num
  cb_pos := by norm_num
  sample := hX
  meansIntegrable := ce_mi θ
  meanLimits := ce_ml θ
  biasLimits := ce_bl θ
end PDDCE
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (hX : IsIIDSample P X O) (hgen : Generates M O) (ε : ℝ) (hε : 0 < ε) (Zε : Set (Vec q))
    (hZ : M.IsPlaceboSupport ε Zε) (h1 : M.Assumption1) (h2 : M.Assumption2 ε Zε)
    (h3 : M.Assumption3 ε) (h4 : M.Assumption4 ε) (hp hm : ℝ → Vec q → ℝ)
    (hbp : M.IsBridgePlus ε hp) (hbm : M.IsBridgeMinus ε hm) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (heq1 : Eq1AS M ε hp hm g γ) (hsharp : M.IsSharp ε)
    (hW : M.PlaceboOutcomeAtCutoff ε) (h7a : O.Assumption7a ε g)
    (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Filter.Tendsto hn Filter.atTop (nhds 0))
    (hnh : Filter.Tendsto (fun n : ℕ => (n : ℝ) * hn n) Filter.atTop Filter.atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε)
    (hlim : O.MeanLimits)
    (hinv : ∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det),
    ConvInProb P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).tauHatPdd (path X ω) n)
      M.tau0) := by
  intro H
  classical
  let P := MeasureTheory.Measure.infinitePi fun _ : ℕ => (PDDCE.O (1/2)).law
  let X : ℕ → (ℕ → Obs 1) → Obs 1 := fun i ω => ω i
  have hX := PDDCE.ce_iid (1/2)
  have hX' : IsIIDSample P X (PDDCE.O (1/4)) :=
    PDDCE.fin_iid_transfer P X _ _ hX (PDDCE.ce_law (1/2) (1/4))
  have hP : MeasureTheory.IsProbabilityMeasure P := hX.1
  have key : ∀ (θ : NNReal) (h0 : 0 < θ) (h1 : θ < 1), IsIIDSample P X (PDDCE.O θ) →
      ConvInProb P (fun n ω => (⟨PDDCE.Kk, 0, PDDCE.hseq n, PDDCE.hseq n⟩ : Tuning).tauHatPdd
        (path X ω) n) (θ : ℝ) := by
    intro θ h0 h1 hXθ
    have := @H (ℕ → Obs 1) _ 1 Bool Bool Unit Unit _ _ _ _ (PDDCE.M θ h0 h1) (PDDCE.O θ) P X hXθ
      (PDDCE.ce_gen θ h0 h1) (1/2) (by norm_num) Set.univ (PDDCE.ce_support θ h0 h1)
      (PDDCE.ce_a1 θ h0 h1) (PDDCE.ce_a2 θ h0 h1) (PDDCE.ce_a3 θ h0 h1) (PDDCE.ce_a4 θ h0 h1)
      PDDCE.hp PDDCE.hm (PDDCE.ce_bp θ h0 h1) (PDDCE.ce_bm θ h0 h1) PDDCE.gg PDDCE.γγ
      (PDDCE.ce_eq1 θ h0 h1) (PDDCE.ce_sharp θ h0 h1) (PDDCE.ce_hW θ h0 h1)
      (PDDCE.ce_a7 θ).1 PDDCE.Kk PDDCE.ce_a8 PDDCE.hseq PDDCE.ce_hpos PDDCE.ce_h0 PDDCE.ce_nh
      (PDDCE.ce_mi θ) (PDDCE.ce_ui θ) (PDDCE.ce_ml θ)
      (fun s => ⟨(PDDCE.ce_inv θ s).1, (PDDCE.ce_inv θ s).2.1⟩)
    rw [PDDCE.fin_tau] at this
    exact this
  have e1 := key (1/2) PDDCE.fin_h0 PDDCE.fin_h1 hX
  have e2 := key (1/4) PDDCE.fin_h0' PDDCE.fin_h1' hX'
  have := PDDCE.fin_convInProb_unique P _ _ _ e1 e2
  norm_num at this
