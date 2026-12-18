-- Prove2me | solution 1 for SelectionBiasReg.lemma_C_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:51.561076+00:00
-- url     : https://prove2.me/submissions/6e1c9f4d-e8d0-4854-83e1-c4e97687a15f

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace L41

variable {X : Type*} [MeasurableSpace X]

lemma measurable_some' : Measurable (some : ℝ → Option ℝ) := fun _ h => h

lemma measurable_getD : Measurable (fun o : Option ℝ => o.getD 0) := fun _ hB => hB

lemma measurableSet_ne_none : MeasurableSet {o : Option ℝ | o ≠ none} := by
  show MeasurableSet (some ⁻¹' {o : Option ℝ | o ≠ none})
  convert MeasurableSet.univ (α := ℝ)
  ext y; simp

lemma measurableSet_N : MeasurableSet {z : X × Option ℝ | z.2 ≠ none} :=
  measurable_snd measurableSet_ne_none

lemma measurable_G : Measurable (fun z : X × Option ℝ => (z.1, z.2.getD 0)) :=
  measurable_fst.prodMk (measurable_getD.comp measurable_snd)

lemma measurable_reveal {f : X → ℝ} {s : X → ℝ → ℝ} (hf : Measurable f)
    (hs : Measurable (Function.uncurry s)) : Measurable (reveal f s) := by
  unfold reveal
  refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
  have hY : Measurable (fun p : (X × ℝ) × ℝ => f p.1.1 + p.1.2) :=
    (hf.comp (measurable_fst.comp measurable_fst)).add (measurable_snd.comp measurable_fst)
  have hS : Measurable (fun p : (X × ℝ) × ℝ => s p.1.1 (f p.1.1 + p.1.2)) :=
    hs.comp ((measurable_fst.comp measurable_fst).prodMk hY)
  exact Measurable.ite (measurableSet_le measurable_snd hS) (measurable_some'.comp hY)
    measurable_const

/-- The observed (uncensored) part of a law on `X × (ℝ ∪ {∅})`, as a measure on `X × ℝ`. -/
noncomputable def obsPart (ρ : Measure (X × Option ℝ)) : Measure (X × ℝ) :=
  (ρ.restrict {z | z.2 ≠ none}).map (fun z => (z.1, z.2.getD 0))

lemma obsPart_apply (ρ : Measure (X × Option ℝ)) {E : Set (X × ℝ)} (hE : MeasurableSet E) :
    obsPart ρ E = ρ ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩
      {z | z.2 ≠ none}) := by
  rw [obsPart, Measure.map_apply measurable_G hE, Measure.restrict_apply (measurable_G hE)]

/-- A finite measure on `X × (ℝ ∪ {∅})` is determined by its `X`-marginal and its observed part. -/
lemma measure_formula (ρ : Measure (X × Option ℝ)) [IsFiniteMeasure ρ]
    {C : Set (X × Option ℝ)} (hC : MeasurableSet C) :
    ρ C = obsPart ρ ((fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C) +
      ((ρ.map Prod.fst) ((fun x : X => (x, (none : Option ℝ))) ⁻¹' C) -
        obsPart ρ (((fun x : X => (x, (none : Option ℝ))) ⁻¹' C) ×ˢ Set.univ)) := by
  have hm1 : Measurable (fun p : X × ℝ => (p.1, some p.2)) :=
    measurable_fst.prodMk (measurable_some'.comp measurable_snd)
  have hm2 : Measurable (fun x : X => (x, (none : Option ℝ))) :=
    measurable_id.prodMk measurable_const
  set E := (fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C with hEdef
  set A := (fun x : X => (x, (none : Option ℝ))) ⁻¹' C with hAdef
  have hE : MeasurableSet E := hm1 hC
  have hA : MeasurableSet A := hm2 hC
  set N := {z : X × Option ℝ | z.2 ≠ none}
  rw [obsPart_apply _ hE, obsPart_apply _ (hA.prod MeasurableSet.univ),
    Measure.map_apply measurable_fst hA]
  have h1 : C ∩ N = (fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩ N := by
    ext ⟨x, o⟩
    cases o with
    | none => simp [N]
    | some y => simp [N, E]
  have h2 : C \ N = Prod.fst ⁻¹' A \
      ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' (A ×ˢ Set.univ) ∩ N) := by
    ext ⟨x, o⟩
    cases o with
    | none => simp [N, A]
    | some y => simp [N]
  have h3 : (fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' (A ×ˢ Set.univ) ∩ N ⊆
      Prod.fst ⁻¹' A := by
    intro z hz; exact hz.1.1
  rw [← measure_inter_add_sdiff C measurableSet_N, h1, h2,
    measure_sdiff h3 ((measurable_G (hA.prod MeasurableSet.univ)).inter measurableSet_N).nullMeasurableSet
      (measure_ne_top _ _)]

lemma measure_ext_of (ρ₁ ρ₂ : Measure (X × Option ℝ)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h1 : ρ₁.map Prod.fst = ρ₂.map Prod.fst) (h2 : obsPart ρ₁ = obsPart ρ₂) : ρ₁ = ρ₂ := by
  ext C hC
  rw [measure_formula ρ₁ hC, measure_formula ρ₂ hC, h1, h2]

lemma noiseLaw_univ {q : ℝ → ℝ} (hq : IsProbDensity q) : noiseLaw q Set.univ = 1 := by
  rw [noiseLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hq.2.2]

lemma unifLaw_univ : unifLaw Set.univ = 1 := by
  simp [unifLaw]

lemma unifLaw_Iic {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unifLaw (Set.Iic t) = ENNReal.ofReal t := by
  rw [unifLaw, Measure.restrict_apply measurableSet_Iic]
  apply le_antisymm
  · calc volume (Set.Iic t ∩ Set.Ioo 0 1) ≤ volume (Set.Icc 0 t) := by
          apply measure_mono
          intro u hu; exact ⟨hu.2.1.le, hu.1⟩
      _ = ENNReal.ofReal t := by simp
  · calc ENNReal.ofReal t = volume (Set.Ioo 0 t) := by simp
      _ ≤ volume (Set.Iic t ∩ Set.Ioo 0 1) := by
          apply measure_mono
          intro u hu; exact ⟨hu.2.le, hu.1, lt_of_lt_of_le hu.2 h1⟩

instance unifLaw_isProb : IsProbabilityMeasure unifLaw := ⟨unifLaw_univ⟩

lemma law_map_fst (θ : Tuple X) (h : θ.WellFormed) : θ.law.map Prod.fst = θ.D := by
  obtain ⟨hf, hs, hD, hq⟩ := h
  unfold Tuple.law censoredLaw
  rw [Measure.map_map measurable_fst (measurable_reveal hf hs.1)]
  have : (Prod.fst ∘ reveal θ.f θ.s) = (Prod.fst ∘ Prod.fst) := by funext p; rfl
  have hQ : IsFiniteMeasure (noiseLaw θ.q) := ⟨by rw [noiseLaw_univ hq]; exact ENNReal.one_lt_top⟩
  rw [this, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    unifLaw_univ, one_smul, Measure.map_fst_prod, noiseLaw_univ hq, one_smul]

lemma isFiniteMeasure_law (θ : Tuple X) (h : θ.WellFormed) : IsFiniteMeasure θ.law := by
  have hD := h.2.2.1
  constructor
  have h1 : θ.law Set.univ = θ.D Set.univ := by
    rw [← law_map_fst θ h, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  rw [h1]; exact measure_lt_top _ _

lemma kernel_nonneg (θ : Tuple X) (h : θ.WellFormed) (p : X × ℝ) : 0 ≤ θ.kernel p := by
  unfold Tuple.kernel obsKernel
  exact mul_nonneg (h.2.1.2 _ _).1 (h.2.2.2.2.1 _)

lemma measurable_kernel (θ : Tuple X) (h : θ.WellFormed) : Measurable θ.kernel := by
  unfold Tuple.kernel obsKernel
  have hq : Measurable θ.q := h.2.2.2.1
  exact h.2.1.1.mul (hq.comp (measurable_snd.sub (h.1.comp measurable_fst)))

lemma obsPart_law (θ : Tuple X) (h : θ.WellFormed) :
    obsPart θ.law = (θ.D.prod volume).withDensity (fun p => ENNReal.ofReal (θ.kernel p)) := by
  obtain ⟨hf, hs, hD, hq⟩ := h
  have hQ : IsFiniteMeasure (noiseLaw θ.q) := ⟨by rw [noiseLaw_univ hq]; exact ENNReal.one_lt_top⟩
  have hU : IsFiniteMeasure unifLaw := ⟨by rw [unifLaw_univ]; exact ENNReal.one_lt_top⟩
  ext E hE
  rw [obsPart_apply _ hE, withDensity_apply _ hE]
  unfold Tuple.law censoredLaw
  have hmeas := measurable_reveal hf hs.1
  rw [Measure.map_apply hmeas ((measurable_G hE).inter measurableSet_N)]
  set T : Set (X × ℝ) := {a | (a.1, θ.f a.1 + a.2) ∈ E} with hT
  have hTm : MeasurableSet T :=
    (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)) hE
  set S : X × ℝ → ℝ := fun a => θ.s a.1 (θ.f a.1 + a.2) with hSdef
  have hSm : Measurable S :=
    hs.1.comp (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd))
  have hset : reveal θ.f θ.s ⁻¹'
      ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩ {z | z.2 ≠ none}) =
      {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} := by
    ext p
    simp only [reveal, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, T, S]
    split_ifs with hc
    · simp [hc]
    · simp [hc]
  rw [hset]
  have hmeasset : MeasurableSet {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} :=
    (measurable_fst hTm).inter (measurableSet_le measurable_snd (hSm.comp measurable_fst))
  rw [Measure.prod_apply hmeasset]
  have hsec : ∀ a : X × ℝ, unifLaw (Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1}) =
      T.indicator (fun a => ENNReal.ofReal (S a)) a := by
    intro a
    by_cases ha : a ∈ T
    · rw [Set.indicator_of_mem ha]
      have : Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} = Set.Iic (S a) := by
        ext u; simp [ha]
      rw [this, unifLaw_Iic (hs.2 _ _).1 (hs.2 _ _).2]
    · rw [Set.indicator_of_notMem ha]
      have : Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} = ∅ := by
        ext u; simp [ha]
      rw [this, measure_empty]
  simp_rw [hsec]
  have hind : Measurable (T.indicator (fun a => ENNReal.ofReal (S a))) :=
    (ENNReal.measurable_ofReal.comp hSm).indicator hTm
  rw [lintegral_prod _ hind.aemeasurable]
  rw [← lintegral_indicator hE]
  have hk := measurable_kernel θ ⟨hf, hs, hD, hq⟩
  rw [lintegral_prod (E.indicator fun a => ENNReal.ofReal (θ.kernel a))
    (((ENNReal.measurable_ofReal.comp hk).indicator hE).aemeasurable)]
  apply lintegral_congr; intro x
  have hFm : Measurable (fun ξ => T.indicator (fun a => ENNReal.ofReal (S a)) (x, ξ)) :=
    hind.comp measurable_prodMk_left
  rw [noiseLaw, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun t => ENNReal.ofReal (θ.q t)) from ENNReal.measurable_ofReal.comp hq.1) hFm]
  have htr := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun y => E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)) (θ.f x)
  beta_reduce at htr
  rw [← htr]
  apply lintegral_congr; intro ξ
  simp only [Pi.mul_apply, Function.comp]
  by_cases hm : (x, θ.f x + ξ) ∈ E
  · have hT' : (x, ξ) ∈ T := hm
    rw [Set.indicator_of_mem hT', Set.indicator_of_mem hm]
    simp only [Tuple.kernel, obsKernel, S, add_sub_cancel_left]
    rw [ENNReal.ofReal_mul (hs.2 _ _).1, mul_comm]
  · rw [Set.indicator_of_notMem (show (x, ξ) ∉ T from hm), Set.indicator_of_notMem hm, mul_zero]

lemma law_eq_of (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hD : θ.D = θ'.D)
    (hk : θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel) : θ.law = θ'.law := by
  haveI := isFiniteMeasure_law θ h
  haveI := isFiniteMeasure_law θ' h'
  apply measure_ext_of
  · rw [law_map_fst θ h, law_map_fst θ' h', hD]
  · rw [obsPart_law θ h, obsPart_law θ' h', ← hD]
    apply withDensity_congr_ae
    filter_upwards [hk] with p hp
    rw [hp]

lemma of_law_eq (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hl : θ.law = θ'.law) :
    θ.D = θ'.D ∧ θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel := by
  have hD : θ.D = θ'.D := by rw [← law_map_fst θ h, ← law_map_fst θ' h', hl]
  refine ⟨hD, ?_⟩
  have hw := obsPart_law θ h
  rw [hl, obsPart_law θ' h', ← hD] at hw
  haveI : IsProbabilityMeasure θ.D := h.2.2.1
  have hm1 : AEMeasurable (fun p => ENNReal.ofReal (θ'.kernel p)) (θ.D.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_kernel θ' h')).aemeasurable
  have hm2 : AEMeasurable (fun p => ENNReal.ofReal (θ.kernel p)) (θ.D.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_kernel θ h)).aemeasurable
  have := (withDensity_eq_iff_of_sigmaFinite hm1 hm2).1 hw
  filter_upwards [this] with p hp
  have := congrArg ENNReal.toReal hp
  simp only [ENNReal.toReal_ofReal (kernel_nonneg θ h p),
    ENNReal.toReal_ofReal (kernel_nonneg θ' h' p)] at this
  exact this.symm

end L41

namespace SCC

lemma cMid_pos {η : ℝ} (hη : 0 < η) : 0 < cMid η := by unfold cMid; linarith
lemma eta_lt_cMid {η : ℝ} (hη1 : η < 1) : η < cMid η := by unfold cMid; linarith
lemma cMid_lt_one {η : ℝ} (hη1 : η < 1) : cMid η < 1 := by unfold cMid; linarith

lemma measurable_unif : Measurable unifDensity :=
  (measurable_const.indicator measurableSet_Icc)

lemma measurable_step (η : ℝ) : Measurable (stepDensity η) := by
  unfold stepDensity
  exact (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).add
    (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))

lemma unif_apply (t : ℝ) : unifDensity t = if t ∈ Set.Icc (0:ℝ) 1 then 1 else 0 := by
  unfold unifDensity; simp [Set.indicator_apply]

lemma step_apply (η t : ℝ) : stepDensity η t =
    (if t ∈ Set.Icc (0:ℝ) (1/2) then η / cMid η else 0) +
    (if t ∈ Set.Ioc (1/2:ℝ) 1 then 1 / cMid η else 0) := by
  unfold stepDensity; simp [Set.indicator_apply]

lemma unif_mem : unifDensity ∈ noisesNonneg := by
  refine ⟨⟨measurable_unif, ?_, ?_⟩, ?_, ?_⟩
  · intro t; rw [unif_apply]; split_ifs <;> norm_num
  · have : (fun t => ENNReal.ofReal (unifDensity t)) = (Set.Icc (0:ℝ) 1).indicator 1 := by
      funext t; rw [unif_apply]; simp only [Set.indicator_apply]; split_ifs <;> simp
    rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; simp
  · intro t ht; rw [unif_apply, if_neg]; simp only [Set.mem_Icc, not_and, not_le]; intro h; linarith
  · intro t ht; rw [unif_apply, if_pos ⟨ht.1.le, ht.2.le⟩]; norm_num

lemma step_mem {η : ℝ} (hη : 0 < η) (hη1 : η < 1) : stepDensity η ∈ noisesNonneg := by
  have hc := cMid_pos hη
  refine ⟨⟨measurable_step η, ?_, ?_⟩, ?_, ?_⟩
  · intro t; rw [step_apply]
    have : 0 ≤ η / cMid η := by positivity
    have : 0 ≤ 1 / cMid η := by positivity
    split_ifs <;> linarith
  · have : (fun t => ENNReal.ofReal (stepDensity η t)) = fun t =>
        ENNReal.ofReal (η / cMid η) * (Set.Icc (0:ℝ) (1/2)).indicator 1 t +
        ENNReal.ofReal (1 / cMid η) * (Set.Ioc (1/2:ℝ) 1).indicator 1 t := by
      funext t; rw [step_apply]
      by_cases h1 : t ∈ Set.Icc (0:ℝ) (1/2)
      · have h2 : t ∉ Set.Ioc (1/2:ℝ) 1 := fun h => by linarith [h.1, h1.2]
        rw [if_pos h1, if_neg h2, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]; simp
      · by_cases h2 : t ∈ Set.Ioc (1/2:ℝ) 1
        · rw [if_neg h1, if_pos h2, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]; simp
        · rw [if_neg h1, if_neg h2, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; simp
    rw [this, lintegral_add_left]
    · rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc),
        lintegral_const_mul _ (measurable_one.indicator measurableSet_Ioc)]
      rw [lintegral_indicator_one measurableSet_Icc,
        lintegral_indicator_one measurableSet_Ioc, Real.volume_Icc, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [ENNReal.ofReal_eq_one]
      unfold cMid at *; field_simp; ring
    · exact measurable_const.mul (measurable_one.indicator measurableSet_Icc)
  · intro t ht; rw [step_apply, if_neg, if_neg]; norm_num
    · simp only [Set.mem_Ioc, not_and, not_le]; intro h; linarith
    · simp only [Set.mem_Icc, not_and, not_le]; intro h; linarith
  · intro t ht; rw [step_apply]
    have : 0 < η / cMid η := by positivity
    have : 0 < 1 / cMid η := by positivity
    by_cases h : t ≤ 1/2
    · rw [if_pos ⟨ht.1.le, h⟩, if_neg (fun h' => by linarith [h'.1])]; linarith
    · rw [if_neg (fun h' => h h'.2), if_pos ⟨lt_of_not_ge h, ht.2.le⟩]; linarith

variable {X : Type*} [MeasurableSpace X]

lemma const_mem {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (constSelector η : X → ℝ → ℝ) ∈ selectorsEta η := by
  refine ⟨measurable_const, fun x y => ⟨(eta_lt_cMid hη1).le, (cMid_lt_one hη1).le⟩⟩

lemma stepSel_mem {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {f : X → ℝ} (hf : Measurable f) :
    stepSelector η f ∈ selectorsEta η := by
  refine ⟨?_, fun x y => ?_⟩
  · have hf1 : Measurable (fun p : X × ℝ => f p.1) := hf.comp measurable_fst
    unfold stepSelector Function.uncurry
    refine Measurable.ite (measurableSet_le measurable_snd (hf1.add measurable_const)) measurable_const
      (Measurable.ite (measurableSet_le measurable_snd (hf1.add measurable_const)) measurable_const
        measurable_const)
  · unfold stepSelector; split_ifs <;> constructor <;> linarith

lemma selectorsEta_isSelector {η : ℝ} (hη : 0 < η) {s : X → ℝ → ℝ} (hs : s ∈ selectorsEta η) :
    IsSelector s := ⟨hs.1, fun x y => ⟨hη.le.trans (hs.2 x y).1, (hs.2 x y).2⟩⟩

lemma kernel_eq (η : ℝ) (hη : 0 < η) (f : X → ℝ) (x : X) (y : ℝ) :
    obsKernel f (stepSelector η f) unifDensity x y =
      obsKernel f (constSelector η) (stepDensity η) x y := by
  have hc := cMid_pos hη
  unfold obsKernel constSelector stepSelector
  rw [unif_apply, step_apply]
  by_cases h0 : y - f x < 0
  · have a1 : ¬ (y - f x ∈ Set.Icc (0:ℝ) 1) := fun h => by linarith [h.1]
    have a2 : ¬ (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := fun h => by linarith [h.1]
    have a3 : ¬ (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := fun h => by linarith [h.1]
    rw [if_neg a1, if_neg a2, if_neg a3]; simp
  by_cases h1 : y - f x ≤ 1/2
  · have b0 : y ≤ f x + 1/2 := by linarith
    have a1 : (y - f x ∈ Set.Icc (0:ℝ) 1) := ⟨by linarith, by linarith⟩
    have a2 : (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := ⟨by linarith, h1⟩
    have a3 : ¬ (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := fun h => by linarith [h.1]
    rw [if_pos b0, if_pos a1, if_pos a2, if_neg a3]
    field_simp; ring
  by_cases h2 : y - f x ≤ 1
  · have b0 : ¬ (y ≤ f x + 1/2) := by intro h; linarith
    have b1 : y ≤ f x + 1 := by linarith
    have a1 : (y - f x ∈ Set.Icc (0:ℝ) 1) := ⟨by linarith, h2⟩
    have a2 : ¬ (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := fun h => h1 h.2
    have a3 : (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := ⟨by linarith, h2⟩
    rw [if_neg b0, if_pos b1, if_pos a1, if_neg a2, if_pos a3]
    field_simp; ring
  · have a1 : ¬ (y - f x ∈ Set.Icc (0:ℝ) 1) := fun h => h2 h.2
    have a2 : ¬ (y - f x ∈ Set.Icc (0:ℝ) (1/2)) := fun h => h1 h.2
    have a3 : ¬ (y - f x ∈ Set.Ioc (1/2:ℝ) 1) := fun h => h2 h.2
    rw [if_neg a1, if_neg a2, if_neg a3]; simp

lemma stepSel_ne {η : ℝ} (hη1 : η < 1) (f : X → ℝ) (x : X) (y : ℝ) :
    stepSelector η f x y ≠ constSelector η x y := by
  have h1 := eta_lt_cMid hη1
  have h2 := cMid_lt_one hη1
  unfold stepSelector constSelector
  split_ifs <;> intro h <;> linarith

lemma prod_univ_pos (μ : Measure X) [IsProbabilityMeasure μ] {A : Set (X × ℝ)}
    (hA : A = Set.univ) : 0 < (μ.prod volume) A := by
  rw [hA, ← Set.univ_prod_univ, Measure.prod_prod]; simp

end SCC

namespace SCC

variable {X : Type*} [MeasurableSpace X]

/-- the two tuples with equal laws -/
lemma not_selId {F : Set (X → ℝ)} {S : Set (X → ℝ → ℝ)} {D : Set (Measure X)} {Q : Set (ℝ → ℝ)}
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (f : X → ℝ) (hf : Measurable f) (hfF : f ∈ F)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : μ ∈ D)
    (hS1 : stepSelector η f ∈ S) (hS2 : constSelector η ∈ S)
    (hQ1 : unifDensity ∈ Q) (hQ2 : stepDensity η ∈ Q) :
    ¬ SelectorIdentifiable F S D Q := by
  rintro ⟨ψ, hψ⟩
  let θ1 : Tuple X := ⟨f, stepSelector η f, μ, unifDensity⟩
  let θ2 : Tuple X := ⟨f, constSelector η, μ, stepDensity η⟩
  have w1 : θ1.WellFormed := ⟨hf, selectorsEta_isSelector hη (stepSel_mem hη hη1 hf),
    inferInstance, unif_mem.1⟩
  have w2 : θ2.WellFormed := ⟨hf, selectorsEta_isSelector hη (const_mem hη hη1),
    inferInstance, (step_mem hη hη1).1⟩
  have hlaw : θ1.law = θ2.law := L41.law_eq_of θ1 θ2 w1 w2 rfl
    (Filter.Eventually.of_forall (fun p => kernel_eq η hη f p.1 p.2))
  have e1 := hψ θ1 ⟨hfF, hS1, hμ, hQ1⟩
  have e2 := hψ θ2 ⟨hfF, hS2, hμ, hQ2⟩
  rw [hlaw] at e1
  have e := e1.symm.trans e2
  rw [Filter.EventuallyEq, ae_iff] at e
  have : 0 < (μ.prod volume) {p : X × ℝ | ¬ Function.uncurry (stepSelector η f) p =
      Function.uncurry (constSelector η) p} :=
    prod_univ_pos μ (Set.eq_univ_of_forall fun p => stepSel_ne hη1 f p.1 p.2)
  exact this.ne' e

end SCC

namespace SCC

lemma c4F_meas {d : ℕ} {Xs : Set (Rd d)} {B : ℝ} {f : Xs → ℝ} (hf : f ∈ c4F Xs B) :
    Measurable f := by
  obtain ⟨w, -, hw⟩ := hf
  have : f = fun x : Xs => inner ℝ w (x : Rd d) := funext hw
  rw [this]
  exact (continuous_const.inner continuous_subtype_val).measurable

end SCC

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.SCC in
theorem solution {d : ℕ} (Xs : Set (Rd d)) (η R B : ℝ) (f₀ : Xs → ℝ) (Dstar : Measure Xs)
    (hP : C4Params Xs η R B f₀ Dstar) :
    ¬ Condition3 (c4F Xs B) (c4S Xs η f₀) {Dstar} (c4Q η) ∧
      ¬ SelectorIdentifiable (c4F Xs B) (c4S Xs η f₀) {Dstar} (c4Q η) := by
  haveI := hP.prob
  have hη := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hf := c4F_meas hP.f₀_mem
  constructor
  · intro h
    refine h Dstar rfl _ (Or.inr rfl) _ (Or.inl rfl)
      (prod_univ_pos Dstar (Set.eq_univ_of_forall fun p => stepSel_ne hη1 f₀ p.1 p.2))
      f₀ hP.f₀_mem f₀ hP.f₀_mem _ (Or.inl rfl) _ (Or.inr rfl) ?_
    exact Filter.Eventually.of_forall (fun p => kernel_eq η hη f₀ p.1 p.2)
  · exact not_selId hη hη1 f₀ hf hP.f₀_mem Dstar rfl (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (Or.inr rfl)
