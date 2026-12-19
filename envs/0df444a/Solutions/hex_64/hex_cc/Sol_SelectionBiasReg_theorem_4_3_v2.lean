-- Prove2me | solution 1 for SelectionBiasReg.theorem_4_3_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:35:39.094878+00:00
-- url     : https://prove2.me/submissions/880a837e-caf1-43dd-a555-891a8f869632

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_71.hex_a3.Def_SelectionBiasReg_Regularity_v2
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Theorems.hex_46.hex_a7.Thm_SelectionBiasReg_corollary_B_2_v2
import Theorems.hex_74.hex_be.Thm_SelectionBiasReg_proposition_4_5
import Theorems.hex_5e.hex_48.Thm_FoundationsML_MultiClass_empirical_frequency_lower_tail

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

namespace CB
open L41 TVL L46 L45

variable {X : Type*} [MeasurableSpace X]

/-! ### Covering numbers with centres in the class -/

lemma coverNumIn_le_card {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) {H : Set α} (C : Finset α)
    (hC : (↑C : Set α) ⊆ H) (hcov : ∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ) :
    coverNumIn dist γ H ≤ C.card :=
  iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le hcov le_rfl))

lemma exists_cover_eq {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) {H : Set α}
    (h : coverNumIn dist γ H ≠ ⊤) :
    ∃ C : Finset α, (↑C : Set α) ⊆ H ∧ (∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ) ∧
      (C.card : ℕ∞) = coverNumIn dist γ H := by
  classical
  set T : Set ℕ∞ := {n | ∃ C : Finset α, (↑C : Set α) ⊆ H ∧
      (∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ) ∧ (C.card : ℕ∞) = n} with hTdef
  have hT : coverNumIn dist γ H = sInf T := by
    apply le_antisymm
    · apply le_sInf; rintro n ⟨C, h1, h2, rfl⟩; exact coverNumIn_le_card dist γ C h1 h2
    · unfold coverNumIn
      exact le_iInf fun C => le_iInf fun h1 => le_iInf fun h2 => sInf_le ⟨C, h1, h2, rfl⟩
  have hne : T.Nonempty := by
    by_contra hT0
    rw [Set.not_nonempty_iff_eq_empty] at hT0
    rw [hT, hT0, sInf_empty] at h; exact h rfl
  obtain ⟨C, h1, h2, hc⟩ := csInf_mem hne
  exact ⟨C, h1, h2, hc.trans hT.symm⟩

lemma coverNumIn_anti {α : Type*} (dist : α → α → ENNReal) {γ γ' : ℝ} (hγ : γ ≤ γ') (H : Set α) :
    coverNumIn dist γ' H ≤ coverNumIn dist γ H := by
  unfold coverNumIn
  refine le_iInf fun C => le_iInf fun h1 => le_iInf fun h2 => ?_
  refine iInf_le_of_le C (iInf_le_of_le h1 (iInf_le_of_le ?_ le_rfl))
  intro h hh
  obtain ⟨c, hc, hd⟩ := h2 h hh
  exact ⟨c, hc, hd.trans (ENNReal.ofReal_le_ofReal hγ)⟩

lemma one_le_coverNumIn {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) {H : Set α}
    (hH : H.Nonempty) : 1 ≤ coverNumIn dist γ H := by
  unfold coverNumIn
  refine le_iInf fun C => le_iInf fun _ => le_iInf fun h2 => ?_
  obtain ⟨h, hh⟩ := hH
  obtain ⟨c, hc, -⟩ := h2 h hh
  exact Nat.one_le_cast.2 (Finset.card_pos.2 ⟨c, hc⟩)

/-! ### Analytic lemmas -/

lemma wf_of_mem {F : Set (X → ℝ)} {S : Set (X → ℝ → ℝ)} {D : Set (Measure X)} {Q : Set (ℝ → ℝ)}
    (hcl : ClassesWF F S D Q) {θ : Tuple X} (h : θ ∈ cartesian F S D Q) : θ.WellFormed :=
  ⟨hcl.1 _ h.1, hcl.2.1 _ h.2.1, hcl.2.2.1 _ h.2.2.1, hcl.2.2.2 _ h.2.2.2⟩

lemma probDensity_law (q : ℝ → ℝ) (hq : IsProbDensity q) : IsProbabilityMeasure (noiseLaw q) :=
  ⟨noiseLaw_univ hq⟩

lemma lintegral_le_of_smooth {α : Type*} [MeasurableSpace α] {c : ℝ} {P μ0 : Measure α}
    (h : IsSmooth c P μ0) (g : α → ENNReal) :
    ∫⁻ z, g z ∂P ≤ ENNReal.ofReal (1 / c) * ∫⁻ z, g z ∂μ0 := by
  have hle : P ≤ ENNReal.ofReal (1 / c) • μ0 := by
    rw [Measure.le_iff]; intro A hA
    simpa using h A hA
  calc ∫⁻ z, g z ∂P ≤ ∫⁻ z, g z ∂(ENNReal.ofReal (1 / c) • μ0) := lintegral_mono' hle le_rfl
    _ = _ := lintegral_smul_measure _ _

lemma key_half (a b : ℝ → ℝ) (ha : IsProbDensity a) (hb : IsProbDensity b) :
    ∫⁻ t, (ENNReal.ofReal (a t) - ENNReal.ofReal (b t)) ≤
      ENNReal.ofReal (tvDist (noiseLaw a) (noiseLaw b)) := by
  haveI := probDensity_law a ha; haveI := probDensity_law b hb
  set E := {t | b t < a t}
  have hE : MeasurableSet E := measurableSet_lt hb.1 ha.1
  have hmb : Measurable (fun t => ENNReal.ofReal (b t)) := ENNReal.measurable_ofReal.comp hb.1
  have hz : (fun t => ENNReal.ofReal (a t) - ENNReal.ofReal (b t)) =
      E.indicator (fun t => ENNReal.ofReal (a t) - ENNReal.ofReal (b t)) := by
    funext t
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      exact tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (not_lt.1 ht))
  rw [hz, lintegral_indicator hE]
  have hfin : ∫⁻ t in E, ENNReal.ofReal (b t) ≠ ⊤ := by
    rw [← withDensity_apply _ hE]; exact measure_ne_top (noiseLaw b) E
  rw [lintegral_sub hmb hfin ((ae_restrict_iff' hE).2
    (ae_of_all _ fun t ht => ENNReal.ofReal_le_ofReal (le_of_lt ht)))]
  rw [← withDensity_apply _ hE, ← withDensity_apply _ hE]
  exact sub_le_tv (noiseLaw a) (noiseLaw b) hE

/-- `‖q − q'‖₁ ≤ 2 d_TV(Q, Q')` for probability densities. -/
lemma l1_le_two_tv (q q' : ℝ → ℝ) (hq : IsProbDensity q) (hq' : IsProbDensity q') :
    ∫⁻ t, ENNReal.ofReal |q t - q' t| ≤ 2 * ENNReal.ofReal (tvDist (noiseLaw q) (noiseLaw q')) := by
  have e : (fun t => ENNReal.ofReal |q t - q' t|) = fun t =>
      (ENNReal.ofReal (q t) - ENNReal.ofReal (q' t)) + (ENNReal.ofReal (q' t) - ENNReal.ofReal (q t)) :=
    funext fun t => ofReal_abs_sub _ _ (hq.2.1 t) (hq'.2.1 t)
  have hm : Measurable (fun t => ENNReal.ofReal (q t) - ENNReal.ofReal (q' t)) :=
    (ENNReal.measurable_ofReal.comp hq.1).sub (ENNReal.measurable_ofReal.comp hq'.1)
  rw [e, lintegral_add_left hm, two_mul]
  refine add_le_add (key_half q q' hq hq') ?_
  rw [tvDist_comm]; exact key_half q' q hq' hq

lemma lintegral_jointLaw (f : X → ℝ) (D : Measure X) [IsProbabilityMeasure D] (q : ℝ → ℝ)
    (hf : Measurable f) (hq : IsProbDensity q) {g : X × ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ p, g p ∂(jointLaw f D q) =
      ∫⁻ x, ∫⁻ y, g (x, y) * ENNReal.ofReal (q (y - f x)) ∂volume ∂D := by
  haveI := probDensity_law q hq
  have hφ : Measurable (fun p : X × ℝ => (p.1, f p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  have hgφ : Measurable (fun p : X × ℝ => g (p.1, f p.1 + p.2)) := hg.comp hφ
  rw [jointLaw, lintegral_map hg hφ, lintegral_prod _ hgφ.aemeasurable]
  congr 1; funext x
  have hgx : Measurable (fun t : ℝ => g (x, f x + t)) :=
    hg.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hqm : Measurable (fun t => ENNReal.ofReal (q t)) := ENNReal.measurable_ofReal.comp hq.1
  show ∫⁻ t, g (x, f x + t) ∂(volume.withDensity fun t => ENNReal.ofReal (q t)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hqm hgx]
  simp only [Pi.mul_apply]
  rw [← lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (q t) * g (x, f x + t)) (f x)]
  congr 1; funext y
  simp only [Pi.mul_apply, add_sub_cancel, mul_comm]

lemma pt_bound (a b c d e : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ENNReal.ofReal |a * d - c * e| ≤
      ENNReal.ofReal |a - c| * ENNReal.ofReal d + ENNReal.ofReal |d - b| +
        ENNReal.ofReal |b - e| := by
  have h1 : |a * d - c * e| ≤ |a - c| * d + |d - b| + |b - e| := by
    have e1 : a * d - c * e = (a - c) * d + c * (d - b) + c * (b - e) := by ring
    rw [e1]
    have t1 : |(a - c) * d| = |a - c| * d := by rw [abs_mul, abs_of_nonneg hd]
    have t2 : |c * (d - b)| ≤ |d - b| := by
      rw [abs_mul, abs_of_nonneg hc]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
    have t3 : |c * (b - e)| ≤ |b - e| := by
      rw [abs_mul, abs_of_nonneg hc]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
    calc |(a - c) * d + c * (d - b) + c * (b - e)|
        ≤ |(a - c) * d + c * (d - b)| + |c * (b - e)| := abs_add_le _ _
      _ ≤ |(a - c) * d| + |c * (d - b)| + |c * (b - e)| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [t1]; gcongr
  calc ENNReal.ofReal |a * d - c * e| ≤ ENNReal.ofReal (|a - c| * d + |d - b| + |b - e|) :=
        ENNReal.ofReal_le_ofReal h1
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]

lemma disc_le (θ c : Tuple X) (hθ : θ.WellFormed) (hc : c.WellFormed) (L : ℝ)
    (hlip : TranslationLipschitz L c.q) :
    discrepancy θ.D θ.f θ.s θ.q c.f c.s c.q ≤
      ∫⁻ p, ENNReal.ofReal |θ.s p.1 p.2 - c.s p.1 p.2| ∂(jointLaw θ.f θ.D θ.q) +
      2 * ENNReal.ofReal (tvDist (noiseLaw θ.q) (noiseLaw c.q)) +
      ∫⁻ x, ENNReal.ofReal (L * |θ.f x - c.f x|) ∂θ.D := by
  haveI : IsProbabilityMeasure θ.D := hθ.2.2.1
  obtain ⟨hfθ, hsθ, -, hqθ⟩ := hθ
  obtain ⟨hfc, hsc, -, hqc⟩ := hc
  set g : X × ℝ → ENNReal := fun p => ENNReal.ofReal |θ.s p.1 p.2 - c.s p.1 p.2| with hg
  have mg : Measurable g :=
    ENNReal.measurable_ofReal.comp (hsθ.1.sub hsc.1).abs
  have mθq : Measurable (fun p : X × ℝ => θ.q (p.2 - θ.f p.1)) :=
    hqθ.1.comp (measurable_snd.sub (hfθ.comp measurable_fst))
  have mcq : Measurable (fun p : X × ℝ => c.q (p.2 - θ.f p.1)) :=
    hqc.1.comp (measurable_snd.sub (hfθ.comp measurable_fst))
  have mcq' : Measurable (fun p : X × ℝ => c.q (p.2 - c.f p.1)) :=
    hqc.1.comp (measurable_snd.sub (hfc.comp measurable_fst))
  set A : X × ℝ → ENNReal := fun p => g p * ENNReal.ofReal (θ.q (p.2 - θ.f p.1)) with hA
  set B : X × ℝ → ENNReal := fun p =>
    ENNReal.ofReal |θ.q (p.2 - θ.f p.1) - c.q (p.2 - θ.f p.1)| with hB
  set C : X × ℝ → ENNReal := fun p =>
    ENNReal.ofReal |c.q (p.2 - θ.f p.1) - c.q (p.2 - c.f p.1)| with hC
  have mA : Measurable A := mg.mul (ENNReal.measurable_ofReal.comp mθq)
  have mB : Measurable B := ENNReal.measurable_ofReal.comp (mθq.sub mcq).abs
  have mAB : Measurable (fun p => A p + B p) := mA.add mB
  have step1 : discrepancy θ.D θ.f θ.s θ.q c.f c.s c.q ≤
      ∫⁻ x, ∫⁻ y, (A (x, y) + B (x, y) + C (x, y)) ∂volume ∂θ.D := by
    unfold discrepancy
    refine lintegral_mono fun x => lintegral_mono fun y => ?_
    unfold obsKernel
    exact pt_bound _ _ _ _ _ (hqθ.2.1 _) (hsc.2 _ _).1 (hsc.2 _ _).2
  have step2 : ∫⁻ x, ∫⁻ y, (A (x, y) + B (x, y) + C (x, y)) ∂volume ∂θ.D =
      (∫⁻ x, ∫⁻ y, A (x, y) ∂volume ∂θ.D) + (∫⁻ x, ∫⁻ y, B (x, y) ∂volume ∂θ.D) +
        ∫⁻ x, ∫⁻ y, C (x, y) ∂volume ∂θ.D := by
    have e1 : ∀ x, ∫⁻ y, (A (x, y) + B (x, y) + C (x, y)) =
        (∫⁻ y, A (x, y)) + (∫⁻ y, B (x, y)) + ∫⁻ y, C (x, y) := by
      intro x
      have mABx : Measurable (fun y => A (x, y) + B (x, y)) := mAB.comp measurable_prodMk_left
      have mAx : Measurable (fun y => A (x, y)) := mA.comp measurable_prodMk_left
      rw [lintegral_add_left mABx, lintegral_add_left mAx]
    simp_rw [e1]
    have m1 : Measurable (fun x => (∫⁻ y, A (x, y)) + ∫⁻ y, B (x, y)) :=
      mA.lintegral_prod_right'.add mB.lintegral_prod_right'
    have m2 : Measurable (fun x => ∫⁻ y, A (x, y)) := mA.lintegral_prod_right'
    rw [lintegral_add_left m1, lintegral_add_left m2]
  have tA : ∫⁻ x, ∫⁻ y, A (x, y) ∂volume ∂θ.D =
      ∫⁻ p, g p ∂(jointLaw θ.f θ.D θ.q) := (lintegral_jointLaw θ.f θ.D θ.q hfθ hqθ mg).symm
  have tB : ∫⁻ x, ∫⁻ y, B (x, y) ∂volume ∂θ.D ≤
      2 * ENNReal.ofReal (tvDist (noiseLaw θ.q) (noiseLaw c.q)) := by
    have : ∀ x, ∫⁻ y, B (x, y) = ∫⁻ t, ENNReal.ofReal |θ.q t - c.q t| := fun x =>
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal |θ.q t - c.q t|) (θ.f x)
    simp_rw [this]
    rw [lintegral_const, measure_univ, mul_one]
    exact l1_le_two_tv _ _ hqθ hqc
  have tC : ∫⁻ x, ∫⁻ y, C (x, y) ∂volume ∂θ.D ≤ ∫⁻ x, ENNReal.ofReal (L * |θ.f x - c.f x|) ∂θ.D :=
    lintegral_mono fun x => hlip (θ.f x) (c.f x)
  rw [step2, tA] at step1
  exact step1.trans (by gcongr)

lemma law_tv_le (θ c : Tuple X) (hθ : θ.WellFormed) (hc : c.WellFormed) (L : ℝ)
    (hlip : TranslationLipschitz L c.q) :
    ENNReal.ofReal (tvDist θ.law c.law) ≤ ENNReal.ofReal (tvDist θ.D c.D) +
      (∫⁻ p, ENNReal.ofReal |θ.s p.1 p.2 - c.s p.1 p.2| ∂(jointLaw θ.f θ.D θ.q) +
      2 * ENNReal.ofReal (tvDist (noiseLaw θ.q) (noiseLaw c.q)) +
      ∫⁻ x, ENNReal.ofReal (L * |θ.f x - c.f x|) ∂θ.D) := by
  haveI : IsProbabilityMeasure θ.D := hθ.2.2.1
  set t : Tuple X := ⟨c.f, c.s, θ.D, c.q⟩ with htdef
  have ht : t.WellFormed := ⟨hc.1, hc.2.1, hθ.2.2.1, hc.2.2.2⟩
  haveI := isFiniteMeasure_law θ hθ
  haveI := isFiniteMeasure_law c hc
  haveI := isFiniteMeasure_law t ht
  have a1 : ENNReal.ofReal (tvDist θ.law t.law) ≤ discrepancy θ.D θ.f θ.s θ.q c.f c.s c.q :=
    tv_le_disc θ t hθ ht rfl
  have a2 : tvDist t.law c.law ≤ tvDist θ.D c.D := tv_change_D c hc θ.D
  have a3 := tv_triangle θ.law t.law c.law
  calc ENNReal.ofReal (tvDist θ.law c.law)
      ≤ ENNReal.ofReal (tvDist θ.law t.law + tvDist θ.D c.D) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (tvDist θ.law t.law) + ENNReal.ofReal (tvDist θ.D c.D) :=
        ENNReal.ofReal_add_le
    _ ≤ _ := by rw [add_comm]; gcongr; exact a1.trans (disc_le θ c hθ hc L hlip)

/-- Theorem B.1 bound for one pair: component distances at the scales of Theorem B.1 give
`d_TV(C_θ, C_c) ≤ ε`. -/
lemma law_tv_le_scale {F : Set (X → ℝ)} {S : Set (X → ℝ → ℝ)} {D : Set (Measure X)}
    {Q : Set (ℝ → ℝ)} (hcl : ClassesWF F S D Q) (μ : Measure (X × ℝ)) (ε σ η L : ℝ)
    (hε : 0 < ε) (hσ : 0 < σ) (hη : 0 < η) (hη1 : η < 1) (hL : 0 < L)
    (hA1 : Assumption1 F D Q μ σ L) {θ c : Tuple X} (hθ : θ ∈ cartesian F S D Q)
    (hc : c ∈ cartesian F S D Q)
    (hF : l1Dist (μ.map Prod.fst) θ.f c.f ≤ ENNReal.ofReal (σ * η / (24 * L) * ε))
    (hS : l1DistSel μ θ.s c.s ≤ ENNReal.ofReal (σ ^ 2 * η * ε / 12))
    (hD : tvDistE θ.D c.D ≤ ENNReal.ofReal (η / 24 * ε))
    (hQ : tvDistQ θ.q c.q ≤ ENNReal.ofReal (η * ε / 48)) :
    ENNReal.ofReal (tvDist θ.law c.law) ≤ ENNReal.ofReal ε := by
  have wθ := wf_of_mem hcl hθ
  have wc := wf_of_mem hcl hc
  haveI : IsProbabilityMeasure θ.D := wθ.2.2.1
  have h0 := law_tv_le θ c wθ wc L (hA1.lipschitz_Q c.q hc.2.2.2)
  have hJ : ∫⁻ p, ENNReal.ofReal |θ.s p.1 p.2 - c.s p.1 p.2| ∂(jointLaw θ.f θ.D θ.q) ≤
      ENNReal.ofReal (1 / σ ^ 2) * ENNReal.ofReal (σ ^ 2 * η * ε / 12) :=
    (lintegral_le_of_smooth (hA1.smooth_P θ.f hθ.1 θ.D hθ.2.2.1 θ.q hθ.2.2.2) _).trans
      (by gcongr; exact hS)
  have hmf : Measurable (fun x => ENNReal.ofReal |θ.f x - c.f x|) :=
    ENNReal.measurable_ofReal.comp (wθ.1.sub wc.1).abs
  have hFx : ∫⁻ x, ENNReal.ofReal (L * |θ.f x - c.f x|) ∂θ.D ≤
      ENNReal.ofReal L * (ENNReal.ofReal (1 / σ) * ENNReal.ofReal (σ * η / (24 * L) * ε)) := by
    have e : (fun x => ENNReal.ofReal (L * |θ.f x - c.f x|)) =
        fun x => ENNReal.ofReal L * ENNReal.ofReal |θ.f x - c.f x| :=
      funext fun x => ENNReal.ofReal_mul hL.le
    rw [e, lintegral_const_mul _ hmf]
    gcongr
    exact (lintegral_le_of_smooth (hA1.smooth_D θ.D hθ.2.2.1) _).trans (by gcongr; exact hF)
  have hD' : ENNReal.ofReal (tvDist θ.D c.D) ≤ ENNReal.ofReal (η / 24 * ε) := hD
  have hQ' : ENNReal.ofReal (tvDist (noiseLaw θ.q) (noiseLaw c.q)) ≤ ENNReal.ofReal (η * ε / 48) :=
    hQ
  have k1 : ENNReal.ofReal (1 / σ ^ 2) * ENNReal.ofReal (σ ^ 2 * η * ε / 12) =
      ENNReal.ofReal (η * ε / 12) := by
    rw [← ENNReal.ofReal_mul (p := 1 / σ ^ 2) (by positivity)]; congr 1; field_simp
  have k2 : 2 * ENNReal.ofReal (η * ε / 48) = ENNReal.ofReal (η * ε / 24) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (p := 2) (by norm_num)]; congr 1; ring
  have k3 : ENNReal.ofReal L * (ENNReal.ofReal (1 / σ) * ENNReal.ofReal (σ * η / (24 * L) * ε)) =
      ENNReal.ofReal (η * ε / 24) := by
    rw [← ENNReal.ofReal_mul (p := 1 / σ) (by positivity),
      ← ENNReal.ofReal_mul (p := L) hL.le]; congr 1; field_simp
  have h1 := h0.trans (add_le_add hD' (add_le_add (add_le_add hJ (by gcongr : (2:ENNReal) * ENNReal.ofReal (tvDist (noiseLaw θ.q) (noiseLaw c.q)) ≤ 2 * ENNReal.ofReal (η * ε / 48))) hFx))
  rw [k1, k2, k3] at h1
  have p1 : (0 : ℝ) ≤ η * ε / 12 := by positivity
  have p2 : (0 : ℝ) ≤ η * ε / 24 := by positivity
  have p3 : (0 : ℝ) ≤ η / 24 * ε := by positivity
  rw [← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add (add_nonneg p1 p2) p2,
    ← ENNReal.ofReal_add p3 (add_nonneg (add_nonneg p1 p2) p2)] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith

/-- Theorem B.1 with covers inside the classes. -/
theorem cover_laws_le {d : ℕ} (ε σ η LQ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hη : 0 < η) (hη1 : η < 1)
    (hL : 0 < LQ) (μ : Measure (Rd d × ℝ))
    (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (hF : coverNumIn (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F ≠ ⊤)
    (hS : coverNumIn (l1DistSel μ) (σ ^ 2 * η * ε / 12) S ≠ ⊤)
    (hD : coverNumIn tvDistE (η / 24 * ε) D ≠ ⊤)
    (hQ : coverNumIn tvDistQ (η * ε / 48) Q ≠ ⊤)
    (hA1 : Assumption1 F D Q μ σ LQ) :
    coverNumIn tvDistE ε (Tuple.law '' cartesian F S D Q) ≤
      coverNumIn (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F *
        coverNumIn (l1DistSel μ) (σ ^ 2 * η * ε / 12) S *
        coverNumIn tvDistE (η / 24 * ε) D * coverNumIn tvDistQ (η * ε / 48) Q := by
  classical
  obtain ⟨CF, hCF, hcF, eF⟩ := exists_cover_eq _ _ hF
  obtain ⟨CS, hCS, hcS, eS⟩ := exists_cover_eq _ _ hS
  obtain ⟨CD, hCD, hcD, eD⟩ := exists_cover_eq _ _ hD
  obtain ⟨CQ, hCQ, hcQ, eQ⟩ := exists_cover_eq _ _ hQ
  let Φ : (Rd d → ℝ) × (Rd d → ℝ → ℝ) × Measure (Rd d) × (ℝ → ℝ) → Measure (Rd d × Option ℝ) :=
    fun z => (⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩ : Tuple (Rd d)).law
  let CL := (CF ×ˢ CS ×ˢ CD ×ˢ CQ).image Φ
  have hsub : (↑CL : Set (Measure (Rd d × Option ℝ))) ⊆ Tuple.law '' cartesian F S D Q := by
    intro ρ hρ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hρ
    simp only [Finset.mem_product] at hw
    exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩, ⟨hCF hw.1, hCS hw.2.1, hCD hw.2.2.1, hCQ hw.2.2.2⟩, rfl⟩
  have hcov : ∀ ρ ∈ Tuple.law '' cartesian F S D Q, ∃ c ∈ CL, tvDistE ρ c ≤ ENNReal.ofReal ε := by
    rintro ρ ⟨θ, hθ, rfl⟩
    obtain ⟨cf, hcf, df⟩ := hcF θ.f hθ.1
    obtain ⟨cs, hcs, ds⟩ := hcS θ.s hθ.2.1
    obtain ⟨cD, hcD', dD⟩ := hcD θ.D hθ.2.2.1
    obtain ⟨cq, hcq, dq⟩ := hcQ θ.q hθ.2.2.2
    refine ⟨Φ (cf, cs, cD, cq), Finset.mem_image_of_mem _ (by simp [hcf, hcs, hcD', hcq]), ?_⟩
    have hc : (⟨cf, cs, cD, cq⟩ : Tuple (Rd d)) ∈ cartesian F S D Q :=
      ⟨hCF hcf, hCS hcs, hCD hcD', hCQ hcq⟩
    exact law_tv_le_scale hcl μ ε σ η LQ hε hσ hη hη1 hL hA1 hθ hc df ds dD dq
  calc coverNumIn tvDistE ε (Tuple.law '' cartesian F S D Q) ≤ CL.card :=
        coverNumIn_le_card _ _ CL hsub hcov
    _ ≤ (CF ×ˢ CS ×ˢ CD ×ˢ CQ).card := by exact_mod_cast Finset.card_image_le
    _ = _ := by
        rw [← eF, ← eS, ← eD, ← eQ]
        simp only [Finset.card_product]
        push_cast; ring

end CB

namespace T43
open L41 TVL L46 L45

/-! ### Empirical frequencies and Yatracos sets -/

open Classical in
/-- Empirical frequency `(1/n) #{i : S_i ∈ A}`. -/
noncomputable def emp {Ω : Type*} {n : ℕ} (S : Fin n → Ω) (A : Set Ω) : ℝ :=
  (1 / (n : ℝ)) * ((Finset.univ.filter fun i => S i ∈ A).card : ℝ)

open Classical in
/-- A Yatracos set for the pair `(P, P')`: a measurable set nearly attaining `d_TV(P, P')`. -/
noncomputable def yset {Ω : Type*} [MeasurableSpace Ω] (ζ : ℝ) (P P' : Measure Ω) : Set Ω :=
  if h : ∃ E, MeasurableSet E ∧ tvDist P P' ≤ |(P E).toReal - (P' E).toReal| + ζ then h.choose
  else ∅

lemma yset_spec {Ω : Type*} [MeasurableSpace Ω] {ζ : ℝ} (hζ : 0 < ζ) (P P' : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure P'] :
    MeasurableSet (yset ζ P P') ∧
      tvDist P P' ≤ |(P (yset ζ P P')).toReal - (P' (yset ζ P P')).toReal| + ζ := by
  have hex : ∃ E, MeasurableSet E ∧ tvDist P P' ≤ |(P E).toReal - (P' E).toReal| + ζ := by
    haveI : Nonempty {E : Set Ω // MeasurableSet E} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    have hlt : tvDist P P' - ζ < tvDist P P' := by linarith
    obtain ⟨E, hE⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨E.1, E.2, by linarith⟩
  unfold yset
  rw [dif_pos hex]
  exact hex.choose_spec

/-- The minimum-distance score of candidate `a`. -/
noncomputable def score {Ω ι : Type*} [MeasurableSpace Ω] (ζ : ℝ) (P : ι → Measure Ω)
    (N : Finset ι) {n : ℕ} (S : Fin n → Ω) (a : ι) : NNReal :=
  (N ×ˢ N).sup fun bc =>
    (⟨|(P a (yset ζ (P bc.1) (P bc.2))).toReal - emp S (yset ζ (P bc.1) (P bc.2))|,
      abs_nonneg _⟩ : NNReal)

lemma le_score {Ω ι : Type*} [MeasurableSpace Ω] (ζ : ℝ) (P : ι → Measure Ω)
    (N : Finset ι) {n : ℕ} (S : Fin n → Ω) (a : ι) {b c : ι} (hb : b ∈ N) (hc : c ∈ N) :
    |(P a (yset ζ (P b) (P c))).toReal - emp S (yset ζ (P b) (P c))| ≤ (score ζ P N S a : ℝ) := by
  have := Finset.le_sup (f := fun bc : ι × ι =>
    (⟨|(P a (yset ζ (P bc.1) (P bc.2))).toReal - emp S (yset ζ (P bc.1) (P bc.2))|,
      abs_nonneg _⟩ : NNReal)) (Finset.mem_product.2 ⟨hb, hc⟩ : (b, c) ∈ N ×ˢ N)
  exact_mod_cast this

lemma score_le {Ω ι : Type*} [MeasurableSpace Ω] (ζ : ℝ) (P : ι → Measure Ω)
    (N : Finset ι) {n : ℕ} (S : Fin n → Ω) (a : ι) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ b ∈ N, ∀ c ∈ N, |(P a (yset ζ (P b) (P c))).toReal - emp S (yset ζ (P b) (P c))| ≤ r) :
    (score ζ P N S a : ℝ) ≤ r := by
  have : score ζ P N S a ≤ r.toNNReal := by
    apply Finset.sup_le
    rintro ⟨b, c⟩ hbc
    rw [Finset.mem_product] at hbc
    exact (Real.le_toNNReal_iff_coe_le hr).2 (h b hbc.1 c hbc.2)
  have h2 := (NNReal.coe_le_coe.2 this)
  rwa [Real.coe_toNNReal _ hr] at h2

/-- **Minimum-distance (Yatracos) selection**, deterministic part. -/
lemma yatracos {Ω ι : Type*} [MeasurableSpace Ω] {N : Finset ι} (P : ι → Measure Ω)
    (hP : ∀ i ∈ N, IsFiniteMeasure (P i)) (Pstar : Measure Ω) [IsFiniteMeasure Pstar]
    {ζ ζ' t : ℝ} (hζ' : 0 < ζ') {n : ℕ} (S : Fin n → Ω)
    (hdev : ∀ b ∈ N, ∀ c ∈ N,
      |(Pstar (yset ζ' (P b) (P c))).toReal - emp S (yset ζ' (P b) (P c))| ≤ t)
    {j : ι} (hj : j ∈ N) (hjζ : tvDist (P j) Pstar ≤ ζ)
    {a : ι} (ha : a ∈ N) (hmin : ∀ b ∈ N, score ζ' P N S a ≤ score ζ' P N S b) :
    tvDist (P a) Pstar ≤ 3 * ζ + 2 * t + ζ' := by
  have ht : 0 ≤ t := (abs_nonneg _).trans (hdev j hj j hj)
  haveI := hP j hj
  haveI := hP a ha
  have hζ : 0 ≤ ζ := (tvDist_nonneg _ _).trans hjζ
  have hsj : (score ζ' P N S j : ℝ) ≤ ζ + t := by
    refine score_le ζ' P N S j (by linarith) fun b hb c hc => ?_
    haveI := hP b hb
    haveI := hP c hc
    set A := yset ζ' (P b) (P c)
    have hA : MeasurableSet A := (yset_spec hζ' (P b) (P c)).1
    have e1 := le_tvDist (P j) Pstar hA
    have e2 := hdev b hb c hc
    calc |(P j A).toReal - emp S A|
        ≤ |(P j A).toReal - (Pstar A).toReal| + |(Pstar A).toReal - emp S A| := abs_sub_le _ _ _
      _ ≤ ζ + t := by linarith
  have hsa : (score ζ' P N S a : ℝ) ≤ ζ + t := (NNReal.coe_le_coe.2 (hmin j hj)).trans hsj
  obtain ⟨hA, hAtv⟩ := yset_spec hζ' (P a) (P j)
  set A := yset ζ' (P a) (P j)
  have f1 := le_score ζ' P N S a ha hj
  have f2 := le_score ζ' P N S j ha hj
  have hab : tvDist (P a) (P j) ≤ 2 * ζ + 2 * t + ζ' := by
    have : |(P a A).toReal - (P j A).toReal| ≤
        |(P a A).toReal - emp S A| + |(P j A).toReal - emp S A| := by
      rw [abs_sub_comm ((P j A).toReal)]; exact abs_sub_le _ _ _
    linarith
  have tri := tv_triangle (P a) (P j) Pstar
  linarith

/-! ### Hoeffding with a union bound -/

open Classical in
lemma emp_compl {Ω : Type*} {n : ℕ} (hn : 0 < n) (S : Fin n → Ω) (A : Set Ω) :
    emp S Aᶜ = 1 - emp S A := by
  unfold emp
  have h : ((Finset.univ.filter fun i => S i ∈ Aᶜ).card : ℝ) +
      ((Finset.univ.filter fun i => S i ∈ A).card : ℝ) = n := by
    have h0 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => S i ∈ A)
    rw [Finset.card_univ, Fintype.card_fin] at h0
    rw [add_comm]
    exact_mod_cast (by convert h0 using 3 <;> simp)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul, eq_sub_iff_add_eq,
    ← add_div, div_eq_one_iff_eq hn']
  convert h using 3 <;> congr

lemma dev_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒜 : Finset (Set Ω)) (h𝒜 : ∀ A ∈ 𝒜, MeasurableSet A) (n : ℕ) (hn : 0 < n) (t : ℝ)
    (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin n => P) {S | ∃ A ∈ 𝒜, t < |(P A).toReal - emp S A|} ≤
      ENNReal.ofReal (2 * 𝒜.card * Real.exp (-2 * n * t ^ 2)) := by
  classical
  set E : Set Ω → Set (Fin n → Ω) := fun B => {S | emp S B + t ≤ P.real B}
  have hE : ∀ B, MeasurableSet B → Measure.pi (fun _ : Fin n => P) (E B) ≤
      ENNReal.ofReal (Real.exp (-2 * n * t ^ 2)) := by
    intro B hB
    have h := FoundationsML.MultiClass.empirical_frequency_lower_tail P B hB n hn t ht
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h
  have hsub : {S : Fin n → Ω | ∃ A ∈ 𝒜, t < |(P A).toReal - emp S A|} ⊆
      ⋃ A ∈ 𝒜, (E A ∪ E Aᶜ) := by
    rintro S ⟨A, hA, hlt⟩
    refine Set.mem_biUnion hA ?_
    rcases lt_abs.1 hlt with h1 | h1
    · left; show emp S A + t ≤ P.real A
      rw [measureReal_def]; linarith
    · right; show emp S Aᶜ + t ≤ P.real Aᶜ
      rw [emp_compl hn, measureReal_compl (h𝒜 A hA), probReal_univ, measureReal_def]
      linarith
  calc Measure.pi (fun _ : Fin n => P) {S | ∃ A ∈ 𝒜, t < |(P A).toReal - emp S A|}
      ≤ Measure.pi (fun _ : Fin n => P) (⋃ A ∈ 𝒜, (E A ∪ E Aᶜ)) := measure_mono hsub
    _ ≤ ∑ A ∈ 𝒜, Measure.pi (fun _ : Fin n => P) (E A ∪ E Aᶜ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ A ∈ 𝒜, (ENNReal.ofReal (Real.exp (-2 * n * t ^ 2)) +
          ENNReal.ofReal (Real.exp (-2 * n * t ^ 2))) := by
        refine Finset.sum_le_sum fun A hA => (measure_union_le _ _).trans ?_
        exact add_le_add (hE A (h𝒜 A hA)) (hE Aᶜ (h𝒜 A hA).compl)
    _ = ENNReal.ofReal (2 * 𝒜.card * Real.exp (-2 * n * t ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### Sample-size arithmetic -/

lemma sample_arith (m M : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M) {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hR : 0 < R) (n : ℕ) (hn : 2048 * Real.log (2 * (M : ℝ) / δ) / R ^ 2 ≤ n) :
    2 * ((m * m : ℕ) : ℝ) * Real.exp (-2 * n * (R / 32) ^ 2) ≤ δ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
  set K := 2 * (M : ℝ) / δ with hK
  have hKδ : δ * K = 2 * M := by rw [hK]; field_simp
  have hK2m : 2 * (m : ℝ) ≤ K := by
    rw [hK, le_div_iff₀ hδ]; nlinarith
  have hK1 : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hlog : 4 * Real.log K ≤ 2 * n * (R / 32) ^ 2 := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < R ^ 2)).1 hn
    nlinarith
  have hexp : Real.exp (-2 * n * (R / 32) ^ 2) ≤ (K ^ 4)⁻¹ := by
    have e : Real.exp (4 * Real.log K) = K ^ 4 := by
      rw [show (4 : ℝ) * Real.log K = ((4 : ℕ) : ℝ) * Real.log K by norm_num, Real.exp_nat_mul,
        Real.exp_log hKpos]
    rw [← e, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have hK4 : 2 * ((m * m : ℕ) : ℝ) ≤ δ * K ^ 4 := by
    push_cast
    have a1 : 2 ≤ δ * K := by rw [hKδ]; linarith
    have a2 : (2 * (m : ℝ)) * (2 * m) ≤ K * K := by nlinarith
    have a3 : 2 * ((m : ℝ) * m) ≤ (δ * K) * (K * K) * K := by
      have : (2 : ℝ) * ((m : ℝ) * m) ≤ 2 * (K * K) := by nlinarith
      calc 2 * ((m : ℝ) * m) ≤ 2 * (K * K) * 1 := by linarith
        _ ≤ (δ * K) * (K * K) * K := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right a1 (by positivity)) hK1 (by norm_num)
              (by positivity)
    nlinarith
  calc 2 * ((m * m : ℕ) : ℝ) * Real.exp (-2 * n * (R / 32) ^ 2)
      ≤ 2 * ((m * m : ℕ) : ℝ) * (K ^ 4)⁻¹ := by gcongr
    _ ≤ δ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact hK4

end T43

namespace T43
open L41 TVL L46 L45

open Classical in
/-- Choose a finite set satisfying `good` if one exists. -/
noncomputable def pickCover {α : Type*} (good : Finset α → Prop) : Finset α :=
  if h : ∃ N, good N then h.choose else ∅

lemma pickCover_spec {α : Type*} {good : Finset α → Prop} (h : ∃ N, good N) :
    good (pickCover good) := by
  unfold pickCover; rw [dif_pos h]; exact h.choose_spec

open Classical in
/-- The minimum-distance selection over `N` (default value when `N` is empty). -/
noncomputable def selectT {Ω ι : Type*} [MeasurableSpace Ω] (ζ : ℝ) (P : ι → Measure Ω)
    (N : Finset ι) {n : ℕ} (S : Fin n → Ω) (θ0 : ι) : ι :=
  if hN : N.Nonempty then (N.exists_min_image (score ζ P N S) hN).choose else θ0

lemma selectT_spec {Ω ι : Type*} [MeasurableSpace Ω] (ζ : ℝ) (P : ι → Measure Ω)
    (N : Finset ι) {n : ℕ} (S : Fin n → Ω) (θ0 : ι) (hN : N.Nonempty) :
    selectT ζ P N S θ0 ∈ N ∧
      ∀ b ∈ N, score ζ P N S (selectT ζ P N S θ0) ≤ score ζ P N S b := by
  unfold selectT; rw [dif_pos hN]; exact (N.exists_min_image (score ζ P N S) hN).choose_spec

/-- The admissible covers of the proof of Theorem 4.3 at accuracy `ε`: `N ⊆ Θ`, nonempty,
`|N| ≤ M(ηR(ε)/C)`, and every `C_θ`, `θ ∈ Θ`, within TV distance `R(ε)/32` of some member. -/
def goodC {d : ℕ} (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ)) (D : Set (Measure (Rd d)))
    (Q : Set (ℝ → ℝ)) (μ : Measure (Rd d × ℝ)) (σ L η : ℝ) (R : ℝ → ℝ)
    (Θ : Set (Tuple (Rd d))) (ε : ℝ) (N : Finset (Tuple (Rd d))) : Prop :=
  (↑N : Set (Tuple (Rd d))) ⊆ Θ ∧ N.Nonempty ∧
    (N.card : ℕ∞) ≤ coverProductIn F S D Q μ (η * R ε / thm43Constant σ L) ∧
    ∀ θ ∈ Θ, ∃ θ' ∈ N, tvDist θ.law θ'.law ≤ R ε / 32

lemma law_isProb {X : Type*} [MeasurableSpace X] (θ : Tuple X) (h : θ.WellFormed) :
    IsProbabilityMeasure θ.law := by
  haveI := h.2.2.1
  have h1 : θ.law Set.univ = θ.D Set.univ := by
    rw [← law_map_fst θ h, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
  exact ⟨h1.trans measure_univ⟩

lemma tv_le_one {Ω : Type*} [MeasurableSpace Ω] (P P' : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] : tvDist P P' ≤ 1 := by
  apply tvDist_le; intro E hE
  have h1 : (P E).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have h2 : (P' E).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have h3 : 0 ≤ (P E).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (P' E).toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith

lemma factors_le {a b c e : ℕ∞} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) :
    a ≤ a * b * c * e ∧ b ≤ a * b * c * e ∧ c ≤ a * b * c * e ∧ e ≤ a * b * c * e ∧
      1 ≤ a * b * c * e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc a = a * 1 * 1 * 1 := by simp
      _ ≤ a * b * c * e := by gcongr
  · calc b = 1 * b * 1 * 1 := by simp
      _ ≤ a * b * c * e := by gcongr
  · calc c = 1 * 1 * c * 1 := by simp
      _ ≤ a * b * c * e := by gcongr
  · calc e = 1 * 1 * 1 * e := by simp
      _ ≤ a * b * c * e := by gcongr
  · calc (1 : ℕ∞) = 1 * 1 * 1 * 1 := by simp
      _ ≤ a * b * c * e := by gcongr

lemma scale_aux {x C k s : ℝ} (hx : 0 < x) (hC : 0 < C) (hk : 0 < k) (hks : k ≤ s * C) :
    x / C ≤ x * (s / k) := by
  rw [div_le_iff₀ hC]
  have : 1 ≤ s / k * C := by rw [div_mul_eq_mul_div, le_div_iff₀ hk]; linarith
  nlinarith

/-- Step 1 of the proof of Theorem 4.3: an admissible cover exists. -/
lemma exists_good {d : ℕ} (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q)
    (μ : Measure (Rd d × ℝ)) [IsProbabilityMeasure μ] (σ L : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : 0 < L) (hA1 : Assumption1 F D Q μ σ L) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ → ℝ) {ε : ℝ} (hR : 0 < R ε)
    (hM : coverProductIn F S D Q μ (η * R ε / thm43Constant σ L) ≠ ⊤)
    {θ : Tuple (Rd d)} (hθ : θ ∈ Θ) : ∃ N, goodC F S D Q μ σ L η R Θ ε N := by
  classical
  have hθc := hΘ hθ
  set C := thm43Constant σ L with hCdef
  have hC1 : 3072 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : 1536 * L / σ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : 768 / σ ^ 2 ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  set γ := η * R ε / C with hγ
  have f1 := CB.one_le_coverNumIn (l1Dist (μ.map Prod.fst)) γ ⟨θ.f, hθc.1⟩
  have f2 := CB.one_le_coverNumIn (l1DistSel μ) γ ⟨θ.s, hθc.2.1⟩
  have f3 := CB.one_le_coverNumIn tvDistE γ ⟨θ.D, hθc.2.2.1⟩
  have f4 := CB.one_le_coverNumIn tvDistQ γ ⟨θ.q, hθc.2.2.2⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := factors_le f1 f2 f3 f4
  have hMdef : coverProductIn F S D Q μ γ =
      coverNumIn (l1Dist (μ.map Prod.fst)) γ F * coverNumIn (l1DistSel μ) γ S *
        coverNumIn tvDistE γ D * coverNumIn tvDistQ γ Q := rfl
  by_cases hR64 : R ε < 64
  · set ε' := R ε / 64 with hε'
    have hε'0 : 0 < ε' := by positivity
    have hε'1 : ε' < 1 := by rw [hε']; linarith
    have hηR : 0 < η * R ε := by positivity
    have sF : γ ≤ σ * η / (24 * L) * ε' := by
      have e : σ * η / (24 * L) * ε' = η * R ε * (σ / (1536 * L)) := by
        rw [hε']; field_simp; ring
      rw [e]
      exact scale_aux hηR hCpos (by positivity) (by
        have := (div_le_iff₀ hσ).1 hC2; linarith)
    have sS : γ ≤ σ ^ 2 * η * ε' / 12 := by
      have e : σ ^ 2 * η * ε' / 12 = η * R ε * (σ ^ 2 / 768) := by rw [hε']; ring
      rw [e]
      exact scale_aux hηR hCpos (by positivity) (by
        have := (div_le_iff₀ (by positivity : (0:ℝ) < σ ^ 2)).1 hC3; linarith)
    have sD : γ ≤ η / 24 * ε' := by
      have e : η / 24 * ε' = η * R ε * (1 / 1536) := by rw [hε']; ring
      rw [e]
      exact scale_aux hηR hCpos (by norm_num) (by linarith)
    have sQ : γ ≤ η * ε' / 48 := by
      have e : η * ε' / 48 = η * R ε * (1 / 3072) := by rw [hε']; ring
      rw [e]
      exact scale_aux hηR hCpos (by norm_num) (by linarith)
    have a1 := CB.coverNumIn_anti (l1Dist (μ.map Prod.fst)) sF F
    have a2 := CB.coverNumIn_anti (l1DistSel μ) sS S
    have a3 := CB.coverNumIn_anti tvDistE sD D
    have a4 := CB.coverNumIn_anti tvDistQ sQ Q
    rw [← hMdef] at g1 g2 g3 g4
    obtain ⟨N, hNΘ, -, hNc, hcov⟩ := corollary_B_2_v2 ε' σ η L hε'0 hε'1 hσ hσ1 hη hη1 hL μ F S D Q
      hcl (ne_top_of_le_ne_top hM (a1.trans g1)) (ne_top_of_le_ne_top hM (a2.trans g2))
      (ne_top_of_le_ne_top hM (a3.trans g3)) (ne_top_of_le_ne_top hM (a4.trans g4)) hA1 Θ hΘ
    refine ⟨N, hNΘ, ?_, ?_, ?_⟩
    · obtain ⟨θ', h', -⟩ := hcov θ hθ; exact ⟨θ', h'⟩
    · refine hNc.trans ?_
      rw [hMdef]
      gcongr
    · intro θ1 h1
      obtain ⟨θ', h', hd⟩ := hcov θ1 h1
      exact ⟨θ', h', by rw [hε'] at hd; linarith⟩
  · refine ⟨{θ}, by simpa using hθ, Finset.singleton_nonempty _, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      rw [hMdef]; exact g5
    · intro θ1 h1
      refine ⟨θ, Finset.mem_singleton_self _, ?_⟩
      haveI := law_isProb θ1 (CB.wf_of_mem hcl (hΘ h1))
      haveI := law_isProb θ (CB.wf_of_mem hcl hθc)
      have := tv_le_one θ1.law θ.law
      linarith

end T43

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.L41 SelectionBiasReg.TVL SelectionBiasReg.L46
  SelectionBiasReg.L45 SelectionBiasReg.T43 in
theorem solution {d : ℕ} (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q)
    (μ : Measure (Rd d × ℝ)) [IsProbabilityMeasure μ] (σ L : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : 0 < L) (hA1 : Assumption1 F D Q μ σ L) (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (R : ℝ → ℝ) (hC2 : Condition2 Θ R) :
    ∃ est : ℝ → (n : ℕ) → (Fin n → Rd d × Option ℝ) → (Rd d → ℝ),
      ∀ ε δ : ℝ, 0 < ε → ε < η / 2 → 0 < δ → δ < 1 → 0 < R ε →
        ∀ n : ℕ, coverProductIn F S D Q μ (η * R ε / thm43Constant σ L) ≠ ⊤ →
          2048 * Real.log (2 * ((coverProductIn F S D Q μ (η * R ε / thm43Constant σ L)).toNat : ℝ)
            / δ) / R ε ^ 2 ≤ n →
          ∀ θ ∈ Θ, ENNReal.ofReal η ≤ selectionRate θ →
            Measure.pi (fun _ : Fin n => θ.law)
                {S' | ENNReal.ofReal ε < ∫⁻ x, ENNReal.ofReal |θ.f x - est ε n S' x| ∂θ.D}
              ≤ ENNReal.ofReal δ := by
  classical
  let θ0 : Tuple (Rd d) := ⟨fun _ => 0, fun _ _ => 0, 0, fun _ => 0⟩
  refine ⟨fun ε n S' => (selectT (R ε / 32) Tuple.law
    (pickCover (goodC F S D Q μ σ L η R Θ ε)) S' θ0).f, ?_⟩
  intro ε δ hε hεη hδ hδ1 hR n hM hn θ hθ _hsel
  set ζ := R ε / 32 with hζ
  have hζ0 : 0 < ζ := by positivity
  set N := pickCover (goodC F S D Q μ σ L η R Θ ε) with hNdef
  obtain ⟨hNΘ, hNne, hNcard, hNcov⟩ :=
    pickCover_spec (exists_good F S D Q hcl Θ hΘ μ σ L hσ hσ1 hL hA1 η hη hη1 R hR hM hθ)
  have hθc := hΘ hθ
  have wθ := CB.wf_of_mem hcl hθc
  haveI := law_isProb θ wθ
  have wN : ∀ b ∈ N, b.WellFormed := fun b hb => CB.wf_of_mem hcl (hΘ (hNΘ hb))
  have hfin : ∀ b ∈ N, IsFiniteMeasure b.law := fun b hb => isFiniteMeasure_law b (wN b hb)
  set 𝒜 : Finset (Set (Rd d × Option ℝ)) :=
    (N ×ˢ N).image (fun bc => yset ζ bc.1.law bc.2.law) with h𝒜def
  have h𝒜 : ∀ A ∈ 𝒜, MeasurableSet A := by
    intro A hA
    obtain ⟨bc, hbc, rfl⟩ := Finset.mem_image.1 hA
    rw [Finset.mem_product] at hbc
    haveI := hfin _ hbc.1
    haveI := hfin _ hbc.2
    exact (yset_spec hζ0 bc.1.law bc.2.law).1
  have hmem : ∀ b ∈ N, ∀ c ∈ N, yset ζ b.law c.law ∈ 𝒜 := by
    intro b hb c hc
    rw [h𝒜def, Finset.mem_image]
    exact ⟨(b, c), Finset.mem_product.2 ⟨hb, hc⟩, rfl⟩
  -- the bad event is contained in a large-deviation event
  have hsub : {S' : Fin n → Rd d × Option ℝ | ENNReal.ofReal ε <
      ∫⁻ x, ENNReal.ofReal |θ.f x - (selectT ζ Tuple.law N S' θ0).f x| ∂θ.D} ⊆
      {S' | ∃ A ∈ 𝒜, ζ < |(θ.law A).toReal - emp S' A|} := by
    intro S' hS'
    by_contra hno
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hno
    obtain ⟨ha, hamin⟩ := selectT_spec ζ Tuple.law N S' θ0 hNne
    set a := selectT ζ Tuple.law N S' θ0 with hadef
    have hdev : ∀ b ∈ N, ∀ c ∈ N,
        |(θ.law (yset ζ b.law c.law)).toReal - emp S' (yset ζ b.law c.law)| ≤ ζ :=
      fun b hb c hc => hno _ (hmem b hb c hc)
    obtain ⟨j, hj, hjtv⟩ := hNcov θ hθ
    rw [tvDist_comm] at hjtv
    have hy := yatracos Tuple.law hfin θ.law hζ0 S' hdev hj hjtv ha hamin
    have wa := wN a ha
    have h45 := proposition_4_5 θ a wθ wa
    have hcond := hC2.2 θ hθ a (hNΘ ha) ε hε.le
    have hsep : ¬ ENNReal.ofReal ε ≤ l1Sep θ.D θ.f a.f := by
      intro hle
      have h1 := (hcond hle).trans h45
      have h2 : (5 : ENNReal) * ENNReal.ofReal (tvDist a.law θ.law) ≤
          ENNReal.ofReal (5 * (3 * ζ + 2 * ζ + ζ)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        gcongr
      have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h2)
      rw [hζ] at h3
      linarith
    exact hsep (le_of_lt hS')
  -- sample size
  set M := coverProductIn F S D Q μ (η * R ε / thm43Constant σ L) with hMdef
  have hNM : N.card ≤ M.toNat := by
    have := hNcard
    rw [← ENat.coe_toNat hM] at this
    exact_mod_cast this
  have hm1 : 1 ≤ N.card := Finset.card_pos.2 hNne
  have hM1 : (1 : ℝ) ≤ (M.toNat : ℝ) := by exact_mod_cast hm1.trans hNM
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      rw [h0] at hn
      have hK : 1 < 2 * (M.toNat : ℝ) / δ := by
        rw [lt_div_iff₀ hδ]; linarith
      have := Real.log_pos hK
      have : 0 < 2048 * Real.log (2 * (M.toNat : ℝ) / δ) / R ε ^ 2 := by positivity
      simp at hn; linarith
    · exact h0
  have harith := sample_arith N.card M.toNat hm1 hNM hδ hδ1 hR n hn
  have hcard : 𝒜.card ≤ N.card * N.card :=
    (Finset.card_image_le).trans (by rw [Finset.card_product])
  calc Measure.pi (fun _ : Fin n => θ.law) _
      ≤ Measure.pi (fun _ : Fin n => θ.law) {S' | ∃ A ∈ 𝒜, ζ < |(θ.law A).toReal - emp S' A|} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * 𝒜.card * Real.exp (-2 * n * ζ ^ 2)) :=
        dev_bound θ.law 𝒜 h𝒜 n hnpos ζ hζ0.le
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        refine le_trans ?_ harith
        have : (𝒜.card : ℝ) ≤ ((N.card * N.card : ℕ) : ℝ) := by exact_mod_cast hcard
        gcongr
