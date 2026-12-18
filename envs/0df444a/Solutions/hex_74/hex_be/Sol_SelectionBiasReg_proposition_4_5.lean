-- Prove2me | solution 1 for SelectionBiasReg.proposition_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:46.285756+00:00
-- url     : https://prove2.me/submissions/1664f3cf-8a84-41fe-9839-31fc2c780d81

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation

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

namespace TVL

variable {α : Type*} [MeasurableSpace α]

lemma bdd (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (Set.range fun E : {E : Set α // MeasurableSet E} =>
      |(μ E.1).toReal - (ν E.1).toReal|) := by
  refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
  rintro _ ⟨E, rfl⟩
  have h1 : (μ E.1).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h2 : (ν E.1).toReal ≤ (ν Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h3 : 0 ≤ (μ E.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (ν E.1).toReal := ENNReal.toReal_nonneg
  simp only
  rw [abs_le]; constructor <;> linarith

lemma le_tvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Set α}
    (hE : MeasurableSet E) : |(μ E).toReal - (ν E).toReal| ≤ tvDist μ ν :=
  le_ciSup (bdd μ ν) (⟨E, hE⟩ : {E : Set α // MeasurableSet E})

lemma tvDist_le {μ ν : Measure α} {c : ℝ}
    (h : ∀ E, MeasurableSet E → |(μ E).toReal - (ν E).toReal| ≤ c) : tvDist μ ν ≤ c := by
  haveI : Nonempty {E : Set α // MeasurableSet E} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun E => h E.1 E.2

lemma tvDist_nonneg (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ tvDist μ ν :=
  (abs_nonneg _).trans (le_tvDist μ ν MeasurableSet.empty)

lemma tvDist_comm (μ ν : Measure α) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist
  congr 1; funext E; rw [abs_sub_comm]

/-- Hahn-type comparison: `∫ h dD ≤ ∫ h dD' + (D B - D' B)` for some measurable `B`. -/
lemma lintegral_le_add_hahn (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    ∃ B, MeasurableSet B ∧ ∫⁻ x, h x ∂D ≤ ∫⁻ x, h x ∂D' + (D B - D' B) := by
  set ν := D + D'
  set f := D.rnDeriv ν
  set g := D'.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have eD : ν.withDensity f = D :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right D')
  have eD' : ν.withDensity g = D' :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right' D)
  set B := {x | g x < f x}
  have hB : MeasurableSet B := measurableSet_lt hg hf
  refine ⟨B, hB, ?_⟩
  have hpt : ∀ x, h x * f x ≤ h x * g x + B.indicator (fun x => f x - g x) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have : f x = g x + (f x - g x) := (add_tsub_cancel_of_le (le_of_lt hx)).symm
      calc h x * f x = h x * g x + h x * (f x - g x) := by rw [← mul_add, ← this]
        _ ≤ h x * g x + (f x - g x) := by
            gcongr
            calc h x * (f x - g x) ≤ 1 * (f x - g x) := by gcongr; exact h1 x
              _ = f x - g x := one_mul _
    · rw [Set.indicator_of_notMem hx, add_zero]
      gcongr; exact not_lt.1 hx
  have hgfin : ∫⁻ x in B, g x ∂ν ≠ ⊤ := by
    rw [← withDensity_apply _ hB, eD']; exact measure_ne_top _ _
  calc ∫⁻ x, h x ∂D = ∫⁻ x, h x * f x ∂ν := by
        rw [← eD, lintegral_withDensity_eq_lintegral_mul _ hf hh]
        congr 1; funext x; simp [mul_comm]
    _ ≤ ∫⁻ x, (h x * g x + B.indicator (fun x => f x - g x) x) ∂ν := lintegral_mono hpt
    _ = ∫⁻ x, h x * g x ∂ν + ∫⁻ x, B.indicator (fun x => f x - g x) x ∂ν :=
        lintegral_add_left (hh.mul hg) _
    _ = ∫⁻ x, h x ∂D' + (D B - D' B) := by
        congr 1
        · rw [← eD', lintegral_withDensity_eq_lintegral_mul _ hg hh]
          congr 1; funext x; simp [mul_comm]
        · rw [lintegral_indicator hB, ← eD, ← eD', withDensity_apply _ hB, withDensity_apply _ hB]
          rw [lintegral_sub hg hgfin ((ae_restrict_iff' hB).2 (ae_of_all _ fun x hx => le_of_lt hx))]

lemma sub_le_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D'] {B : Set α}
    (hB : MeasurableSet B) : D B - D' B ≤ ENNReal.ofReal (tvDist D D') := by
  rw [tsub_le_iff_right]
  have h := le_tvDist D D' hB
  have h' : (D B).toReal ≤ tvDist D D' + (D' B).toReal := by
    have := le_abs_self ((D B).toReal - (D' B).toReal); linarith
  calc D B = ENNReal.ofReal (D B).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (tvDist D D' + (D' B).toReal) := ENNReal.ofReal_le_ofReal h'
    _ = ENNReal.ofReal (tvDist D D') + D' B := by
        rw [ENNReal.ofReal_add (tvDist_nonneg D D') ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma lintegral_le_add_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    ∫⁻ x, h x ∂D ≤ ∫⁻ x, h x ∂D' + ENNReal.ofReal (tvDist D D') := by
  obtain ⟨B, hB, hle⟩ := lintegral_le_add_hahn D D' hh h1
  exact hle.trans (by gcongr; exact sub_le_tv D D' hB)

lemma lintegral_ne_top_of_le_one (D : Measure α) [IsFiniteMeasure D] {h : α → ENNReal}
    (h1 : ∀ x, h x ≤ 1) : ∫⁻ x, h x ∂D ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_ne_top D Set.univ) ?_
  calc ∫⁻ x, h x ∂D ≤ ∫⁻ _, 1 ∂D := lintegral_mono h1
    _ = D Set.univ := by simp

/-- `|∫ h dD − ∫ h dD'| ≤ d_TV(D, D')` for measurable `h` with values in `[0, 1]`. -/
lemma abs_lintegral_sub_le_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    |(∫⁻ x, h x ∂D).toReal - (∫⁻ x, h x ∂D').toReal| ≤ tvDist D D' := by
  have fA := lintegral_ne_top_of_le_one D h1
  have fB := lintegral_ne_top_of_le_one D' h1
  have a1 := lintegral_le_add_tv D D' hh h1
  have a2 := lintegral_le_add_tv D' D hh h1
  rw [tvDist_comm D' D] at a2
  have b1 := (ENNReal.toReal_le_toReal fA (by finiteness)).2 a1
  have b2 := (ENNReal.toReal_le_toReal fB (by finiteness)).2 a2
  rw [ENNReal.toReal_add fB ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tvDist_nonneg D D')] at b1
  rw [ENNReal.toReal_add fA ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tvDist_nonneg D D')] at b2
  rw [abs_le]; constructor <;> linarith

end TVL

namespace L46
open L41 TVL

variable {X : Type*} [MeasurableSpace X]

lemma kernel_lintegral_le_one (θ : Tuple X) (h : θ.WellFormed) (x : X) :
    ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y)) ≤ 1 := by
  calc ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y)) ≤ ∫⁻ y, ENNReal.ofReal (θ.q (y - θ.f x)) := by
        apply lintegral_mono; intro y
        apply ENNReal.ofReal_le_ofReal
        unfold Tuple.kernel obsKernel
        exact mul_le_of_le_one_left (h.2.2.2.2.1 _) (h.2.1.2 _ _).2
    _ = ∫⁻ y, ENNReal.ofReal (θ.q y) :=
        lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (θ.q y)) (θ.f x)
    _ = 1 := h.2.2.2.2.2

/-- The conditional probability of the event `C` given `X = x` under the tuple's model. -/
noncomputable def Hfun (θ : Tuple X) (C : Set (X × Option ℝ)) (x : X) : ENNReal :=
  (∫⁻ y, ((fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C).indicator
      (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)) +
    ((fun x : X => (x, (none : Option ℝ))) ⁻¹' C).indicator
      (fun x => 1 - ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y))) x

lemma measurable_Hfun (θ : Tuple X) (h : θ.WellFormed) {C : Set (X × Option ℝ)}
    (hC : MeasurableSet C) : Measurable (Hfun θ C) := by
  have hm1 : Measurable (fun p : X × ℝ => (p.1, some p.2)) :=
    measurable_fst.prodMk (measurable_some'.comp measurable_snd)
  have hm2 : Measurable (fun x : X => (x, (none : Option ℝ))) :=
    measurable_id.prodMk measurable_const
  have hk : Measurable (fun p => ENNReal.ofReal (θ.kernel p)) :=
    ENNReal.measurable_ofReal.comp (measurable_kernel θ h)
  unfold Hfun
  refine Measurable.add ?_ ?_
  · exact (hk.indicator (hm1 hC)).lintegral_prod_right'
  · refine Measurable.indicator ?_ (hm2 hC)
    exact measurable_const.sub (hk.lintegral_prod_right')

lemma Hfun_le_one (θ : Tuple X) (h : θ.WellFormed) (C : Set (X × Option ℝ)) (x : X) :
    Hfun θ C x ≤ 1 := by
  unfold Hfun
  have hle : ∫⁻ y, ((fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C).indicator
      (fun p => ENNReal.ofReal (θ.kernel p)) (x, y) ≤ ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y)) := by
    apply lintegral_mono; intro y
    exact Set.indicator_le_self _ _ _
  have h1 := kernel_lintegral_le_one θ h x
  by_cases hx : x ∈ (fun x : X => (x, (none : Option ℝ))) ⁻¹' C
  · rw [Set.indicator_of_mem hx]
    calc _ ≤ (∫⁻ y, ENNReal.ofReal (θ.kernel (x, y))) +
          (1 - ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y))) := by gcongr
      _ = 1 := add_tsub_cancel_of_le h1
  · rw [Set.indicator_of_notMem hx, add_zero]
    exact hle.trans h1

lemma law_apply (θ : Tuple X) (h : θ.WellFormed) {C : Set (X × Option ℝ)}
    (hC : MeasurableSet C) : θ.law C = ∫⁻ x, Hfun θ C x ∂θ.D := by
  haveI := isFiniteMeasure_law θ h
  haveI : IsProbabilityMeasure θ.D := h.2.2.1
  have hm1 : Measurable (fun p : X × ℝ => (p.1, some p.2)) :=
    measurable_fst.prodMk (measurable_some'.comp measurable_snd)
  have hm2 : Measurable (fun x : X => (x, (none : Option ℝ))) :=
    measurable_id.prodMk measurable_const
  set E := (fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C
  set A := (fun x : X => (x, (none : Option ℝ))) ⁻¹' C
  have hE : MeasurableSet E := hm1 hC
  have hA : MeasurableSet A := hm2 hC
  have hk : Measurable (fun p => ENNReal.ofReal (θ.kernel p)) :=
    ENNReal.measurable_ofReal.comp (measurable_kernel θ h)
  set g : X → ENNReal := fun x => ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y))
  have hg : Measurable g := hk.lintegral_prod_right'
  rw [measure_formula θ.law hC, obsPart_law θ h, law_map_fst θ h,
    withDensity_apply _ hE, withDensity_apply _ (hA.prod MeasurableSet.univ)]
  have e1 : ∫⁻ p in E, ENNReal.ofReal (θ.kernel p) ∂θ.D.prod volume =
      ∫⁻ x, ∫⁻ y, E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y) ∂volume ∂θ.D := by
    rw [← lintegral_indicator hE, lintegral_prod _ (hk.indicator hE).aemeasurable]
  have e2 : ∫⁻ p in A ×ˢ Set.univ, ENNReal.ofReal (θ.kernel p) ∂θ.D.prod volume =
      ∫⁻ x in A, g x ∂θ.D := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← Measure.prod_restrict,
      lintegral_prod _ hk.aemeasurable]
    simp [g]
  have e3 : θ.D A = ∫⁻ x in A, 1 ∂θ.D := by simp
  have hgle : ∀ x, g x ≤ 1 := kernel_lintegral_le_one θ h
  have e4 : ∫⁻ x in A, 1 ∂θ.D - ∫⁻ x in A, g x ∂θ.D = ∫⁻ x in A, (1 - g x) ∂θ.D := by
    rw [lintegral_sub hg]
    · exact ne_top_of_le_ne_top (by simp : ∫⁻ x in A, (1 : ENNReal) ∂θ.D ≠ ⊤)
        (lintegral_mono hgle)
    · exact ae_of_all _ hgle
  rw [e1, e2, e3, e4, ← lintegral_indicator hA, ← lintegral_add_left]
  · rfl
  · exact (hk.indicator hE).lintegral_prod_right'

lemma ofReal_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal |a - b| = (ENNReal.ofReal a - ENNReal.ofReal b) +
      (ENNReal.ofReal b - ENNReal.ofReal a) := by
  rcases le_total a b with hab | hab
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hab), zero_add, ← ENNReal.ofReal_sub _ ha,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hab), add_zero, ← ENNReal.ofReal_sub _ hb,
      abs_of_nonneg (sub_nonneg.2 hab)]

lemma ofReal_le_add_abs (a b : ℝ) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal |a - b| :=
  calc ENNReal.ofReal a ≤ ENNReal.ofReal (b + |a - b|) :=
        ENNReal.ofReal_le_ofReal (by have := le_abs_self (a - b); linarith)
    _ ≤ ENNReal.ofReal b + ENNReal.ofReal |a - b| := ENNReal.ofReal_add_le

lemma measurable_kk (θ : Tuple X) (h : θ.WellFormed) :
    Measurable (fun p => ENNReal.ofReal (θ.kernel p)) :=
  ENNReal.measurable_ofReal.comp (measurable_kernel θ h)

lemma split_sec (θ : Tuple X) (h : θ.WellFormed) {E : Set (X × ℝ)} (hE : MeasurableSet E) (x : X) :
    ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y)) =
      (∫⁻ y, E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)) +
        ∫⁻ y, Eᶜ.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y) := by
  have hm : Measurable (fun y => E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)) :=
    ((measurable_kk θ h).indicator hE).comp measurable_prodMk_left
  rw [← lintegral_add_left hm]
  congr 1; funext y
  exact (Set.indicator_self_add_compl_apply E (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)).symm

lemma sec_le (θ θ' : Tuple X) (h' : θ'.WellFormed) {E : Set (X × ℝ)} (hE : MeasurableSet E)
    (x : X) :
    ∫⁻ y, E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y) ≤
      (∫⁻ y, E.indicator (fun p => ENNReal.ofReal (θ'.kernel p)) (x, y)) +
        ∫⁻ y, ENNReal.ofReal |θ.kernel (x, y) - θ'.kernel (x, y)| := by
  have hm : Measurable (fun y => E.indicator (fun p => ENNReal.ofReal (θ'.kernel p)) (x, y)) :=
    ((measurable_kk θ' h').indicator hE).comp measurable_prodMk_left
  rw [← lintegral_add_left hm]
  apply lintegral_mono; intro y
  by_cases hy : (x, y) ∈ E
  · simp only [Set.indicator_of_mem hy]
    exact ofReal_le_add_abs _ _
  · simp only [Set.indicator_of_notMem hy, zero_add]
    exact bot_le

lemma Hfun_le (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed)
    {C : Set (X × Option ℝ)} (hC : MeasurableSet C) (x : X) :
    Hfun θ C x ≤ Hfun θ' C x + ∫⁻ y, ENNReal.ofReal |θ.kernel (x, y) - θ'.kernel (x, y)| := by
  unfold Hfun
  have hm1 : Measurable (fun p : X × ℝ => (p.1, some p.2)) :=
    measurable_fst.prodMk (measurable_some'.comp measurable_snd)
  set E := (fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C
  have hE : MeasurableSet E := hm1 hC
  set A := (fun x : X => (x, (none : Option ℝ))) ⁻¹' C
  set G := ∫⁻ y, ENNReal.ofReal |θ.kernel (x, y) - θ'.kernel (x, y)|
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    set a := ∫⁻ y, E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)
    set c := ∫⁻ y, Eᶜ.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)
    set a' := ∫⁻ y, E.indicator (fun p => ENNReal.ofReal (θ'.kernel p)) (x, y)
    set c' := ∫⁻ y, Eᶜ.indicator (fun p => ENNReal.ofReal (θ'.kernel p)) (x, y)
    have hs : ∫⁻ y, ENNReal.ofReal (θ.kernel (x, y)) = a + c := split_sec θ h hE x
    have hs' : ∫⁻ y, ENNReal.ofReal (θ'.kernel (x, y)) = a' + c' := split_sec θ' h' hE x
    have h1 : a + c ≤ 1 := hs ▸ kernel_lintegral_le_one θ h x
    have h1' : a' + c' ≤ 1 := hs' ▸ kernel_lintegral_le_one θ' h' x
    have key : ∀ (a c : ENNReal), a + c ≤ 1 → a + (1 - (a + c)) = 1 - c := by
      intro a c hac
      rw [tsub_add_eq_tsub_tsub_swap]
      exact add_tsub_cancel_of_le (ENNReal.le_sub_of_add_le_right
        (ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self hac)) hac)
    have hcc : c' ≤ c + G := by
      have := sec_le θ' θ h hE.compl x
      have hG : ∫⁻ y, ENNReal.ofReal |θ'.kernel (x, y) - θ.kernel (x, y)| = G := by
        congr 1; funext y; rw [abs_sub_comm]
      rw [hG] at this; exact this
    rw [hs, hs', key a c h1, key a' c' h1']
    rw [tsub_le_iff_right]
    calc (1 : ENNReal) ≤ (1 - c') + c' := le_tsub_add
      _ ≤ (1 - c') + (c + G) := add_le_add le_rfl hcc
      _ = 1 - c' + G + c := by ring
  · simp only [Set.indicator_of_notMem hx, add_zero]
    exact sec_le θ θ' h' hE x

lemma law_le_add_disc (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed)
    (hD : θ.D = θ'.D) {C : Set (X × Option ℝ)} (hC : MeasurableSet C) :
    θ.law C ≤ θ'.law C + discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q := by
  rw [law_apply θ h hC, law_apply θ' h' hC, ← hD, discrepancy,
    ← lintegral_add_left (measurable_Hfun θ' h' hC)]
  apply lintegral_mono; intro x
  exact Hfun_le θ θ' h h' hC x

lemma disc_symm (θ θ' : Tuple X) (hD : θ.D = θ'.D) :
    discrepancy θ'.D θ'.f θ'.s θ'.q θ.f θ.s θ.q = discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q := by
  rw [discrepancy, discrepancy, hD]
  congr 1; funext x; congr 1; funext y; rw [abs_sub_comm]

lemma disc_ne_top (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) :
    discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q ≠ ⊤ := by
  haveI : IsProbabilityMeasure θ.D := h.2.2.1
  refine ne_top_of_le_ne_top (b := ∫⁻ _, 2 ∂θ.D) (by simp) ?_
  rw [discrepancy]
  apply lintegral_mono; intro x
  calc ∫⁻ y, ENNReal.ofReal |obsKernel θ.f θ.s θ.q x y - obsKernel θ'.f θ'.s θ'.q x y|
      ≤ ∫⁻ y, (ENNReal.ofReal (θ.kernel (x, y)) + ENNReal.ofReal (θ'.kernel (x, y))) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_add (kernel_nonneg θ h _) (kernel_nonneg θ' h' _)]
        apply ENNReal.ofReal_le_ofReal
        have a1 := kernel_nonneg θ h (x, y)
        have a2 := kernel_nonneg θ' h' (x, y)
        simp only [Tuple.kernel] at a1 a2 ⊢
        rw [abs_le]; constructor <;> linarith
    _ = (∫⁻ y, ENNReal.ofReal (θ.kernel (x, y))) + ∫⁻ y, ENNReal.ofReal (θ'.kernel (x, y)) :=
        lintegral_add_left ((measurable_kk θ h).comp measurable_prodMk_left) _
    _ ≤ 1 + 1 := add_le_add (kernel_lintegral_le_one θ h x) (kernel_lintegral_le_one θ' h' x)
    _ = 2 := by norm_num

lemma tv_le_disc (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hD : θ.D = θ'.D) :
    ENNReal.ofReal (tvDist θ.law θ'.law) ≤ discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q := by
  haveI := isFiniteMeasure_law θ h
  haveI := isFiniteMeasure_law θ' h'
  set d := discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q
  have hd : d ≠ ⊤ := disc_ne_top θ θ' h h'
  refine le_trans (ENNReal.ofReal_le_ofReal (tvDist_le (c := d.toReal) ?_))
    (ENNReal.ofReal_toReal_le)
  intro C hC
  have a1 := law_le_add_disc θ θ' h h' hD hC
  have a2 := law_le_add_disc θ' θ h' h hD.symm hC
  rw [disc_symm θ θ' hD] at a2
  have b1 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).2 a1
  have b2 := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).2 a2
  rw [ENNReal.toReal_add (measure_ne_top _ _) hd] at b1 b2
  rw [abs_le]; constructor <;> linarith

lemma obs_eq (θ : Tuple X) (h : θ.WellFormed) {E : Set (X × ℝ)} (hE : MeasurableSet E) :
    ∫⁻ p in E, ENNReal.ofReal (θ.kernel p) ∂(θ.D.prod volume) =
      θ.law ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩ {z | z.2 ≠ none}) := by
  rw [← withDensity_apply _ hE, ← obsPart_law θ h, obsPart_apply _ hE]

lemma half_bound (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hD : θ.D = θ'.D) :
    ∫⁻ p, (ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) ∂(θ.D.prod volume) ≤
      ENNReal.ofReal (tvDist θ.law θ'.law) := by
  haveI := isFiniteMeasure_law θ h
  haveI := isFiniteMeasure_law θ' h'
  set E1 := {p : X × ℝ | θ'.kernel p < θ.kernel p}
  have hE1 : MeasurableSet E1 := measurableSet_lt (measurable_kernel θ' h') (measurable_kernel θ h)
  have hz : ∀ p, (ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) =
      E1.indicator (fun p => ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) p := by
    intro p
    by_cases hp : p ∈ E1
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      exact tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (not_lt.1 hp))
  have hz' : (fun p => ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) =
      E1.indicator (fun p => ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) :=
    funext hz
  rw [hz', lintegral_indicator hE1]
  have hfin : ∫⁻ p in E1, ENNReal.ofReal (θ'.kernel p) ∂(θ.D.prod volume) ≠ ⊤ := by
    rw [hD, obs_eq θ' h' hE1]; exact measure_ne_top _ _
  rw [lintegral_sub (measurable_kk θ' h') hfin
    ((ae_restrict_iff' hE1).2 (ae_of_all _ fun p hp => ENNReal.ofReal_le_ofReal (le_of_lt hp)))]
  rw [obs_eq θ h hE1, hD, obs_eq θ' h' hE1]
  exact sub_le_tv _ _ ((measurable_G hE1).inter measurableSet_N)

lemma disc_le_two_tv (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hD : θ.D = θ'.D) :
    discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q ≤ 2 * ENNReal.ofReal (tvDist θ.law θ'.law) := by
  have e : discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q =
      ∫⁻ p, (ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) ∂(θ.D.prod volume) +
      ∫⁻ p, (ENNReal.ofReal (θ'.kernel p) - ENNReal.ofReal (θ.kernel p)) ∂(θ.D.prod volume) := by
    have hm1 : Measurable (fun p => ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) :=
      (measurable_kk θ h).sub (measurable_kk θ' h')
    have hma : Measurable (fun p => ENNReal.ofReal |θ.kernel p - θ'.kernel p|) :=
      ENNReal.measurable_ofReal.comp ((measurable_kernel θ h).sub (measurable_kernel θ' h')).abs
    calc discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q
        = ∫⁻ p, ENNReal.ofReal |θ.kernel p - θ'.kernel p| ∂(θ.D.prod volume) := by
          rw [lintegral_prod _ hma.aemeasurable]; rfl
      _ = ∫⁻ p, ((ENNReal.ofReal (θ.kernel p) - ENNReal.ofReal (θ'.kernel p)) +
            (ENNReal.ofReal (θ'.kernel p) - ENNReal.ofReal (θ.kernel p))) ∂(θ.D.prod volume) := by
          congr 1; funext p
          exact ofReal_abs_sub _ _ (kernel_nonneg θ h p) (kernel_nonneg θ' h' p)
      _ = _ := lintegral_add_left hm1 _
  rw [e, two_mul]
  refine add_le_add (half_bound θ θ' h h' hD) ?_
  rw [hD, tvDist_comm]
  exact half_bound θ' θ h' h hD.symm

end L46

namespace L45
open L41 TVL L46

variable {X : Type*} [MeasurableSpace X]

lemma tv_triangle {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] : tvDist μ ρ ≤ tvDist μ ν + tvDist ν ρ :=
  tvDist_le fun _ hE => (abs_sub_le _ _ _).trans (add_le_add (le_tvDist μ ν hE) (le_tvDist ν ρ hE))

lemma tv_D_le (θs θh : Tuple X) (hs : θs.WellFormed) (hh : θh.WellFormed) :
    tvDist θs.D θh.D ≤ tvDist θh.law θs.law := by
  haveI := isFiniteMeasure_law θs hs
  haveI := isFiniteMeasure_law θh hh
  apply tvDist_le; intro B hB
  have e1 : θs.D B = θs.law (Prod.fst ⁻¹' B) := by
    rw [← law_map_fst θs hs, Measure.map_apply measurable_fst hB]
  have e2 : θh.D B = θh.law (Prod.fst ⁻¹' B) := by
    rw [← law_map_fst θh hh, Measure.map_apply measurable_fst hB]
  rw [e1, e2, abs_sub_comm]
  exact le_tvDist _ _ (measurable_fst hB)

lemma tv_change_D (θh : Tuple X) (hh : θh.WellFormed) (μ : Measure X) [IsProbabilityMeasure μ] :
    tvDist (⟨θh.f, θh.s, μ, θh.q⟩ : Tuple X).law θh.law ≤ tvDist μ θh.D := by
  have ht : (⟨θh.f, θh.s, μ, θh.q⟩ : Tuple X).WellFormed := ⟨hh.1, hh.2.1, inferInstance, hh.2.2.2⟩
  haveI : IsProbabilityMeasure θh.D := hh.2.2.1
  apply tvDist_le; intro C hC
  rw [law_apply _ ht hC, law_apply θh hh hC]
  exact abs_lintegral_sub_le_tv μ θh.D (measurable_Hfun θh hh hC) (Hfun_le_one θh hh C)

end L45

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.L41 SelectionBiasReg.TVL SelectionBiasReg.L46
  SelectionBiasReg.L45 in
theorem solution {X : Type*} [MeasurableSpace X] (θs θh : Tuple X)
    (hs : θs.WellFormed) (hh : θh.WellFormed) :
    ENNReal.ofReal (tvDist θs.D θh.D) + discrepancy θs.D θs.f θs.s θs.q θh.f θh.s θh.q ≤
      5 * ENNReal.ofReal (tvDist θh.law θs.law) := by
  haveI := isFiniteMeasure_law θs hs
  haveI := isFiniteMeasure_law θh hh
  haveI : IsProbabilityMeasure θs.D := hs.2.2.1
  haveI : IsProbabilityMeasure θh.D := hh.2.2.1
  have ht : (⟨θh.f, θh.s, θs.D, θh.q⟩ : Tuple X).WellFormed :=
    ⟨hh.1, hh.2.1, hs.2.2.1, hh.2.2.2⟩
  haveI := isFiniteMeasure_law _ ht
  have T0 : 0 ≤ tvDist θh.law θs.law := tvDist_nonneg _ _
  have a1 : tvDist θs.D θh.D ≤ tvDist θh.law θs.law := tv_D_le θs θh hs hh
  have a2 : discrepancy θs.D θs.f θs.s θs.q θh.f θh.s θh.q ≤
      2 * ENNReal.ofReal (tvDist θs.law (⟨θh.f, θh.s, θs.D, θh.q⟩ : Tuple X).law) :=
    disc_le_two_tv θs _ hs ht rfl
  have a3 := tv_triangle θs.law θh.law (⟨θh.f, θh.s, θs.D, θh.q⟩ : Tuple X).law
  have a4 : tvDist θh.law (⟨θh.f, θh.s, θs.D, θh.q⟩ : Tuple X).law ≤ tvDist θs.D θh.D := by
    rw [tvDist_comm]; exact tv_change_D θh hh θs.D
  rw [tvDist_comm θs.law θh.law] at a3
  have a5 : tvDist θs.law (⟨θh.f, θh.s, θs.D, θh.q⟩ : Tuple X).law ≤
      2 * tvDist θh.law θs.law := by linarith
  calc ENNReal.ofReal (tvDist θs.D θh.D) + discrepancy θs.D θs.f θs.s θs.q θh.f θh.s θh.q
      ≤ ENNReal.ofReal (tvDist θh.law θs.law) +
          2 * ENNReal.ofReal (2 * tvDist θh.law θs.law) :=
        add_le_add (ENNReal.ofReal_le_ofReal a1) (a2.trans (by gcongr))
    _ = 5 * ENNReal.ofReal (tvDist θh.law θs.law) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
