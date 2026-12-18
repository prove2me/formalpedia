-- Prove2me | solution 1 for SelectionBiasReg.corollary_B_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:50:25.84478+00:00
-- url     : https://prove2.me/submissions/0064c54d-1719-4449-bb00-64ac22f3ba26

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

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

namespace LB
open L41 TVL

/-- A "junk" centre: a measure with sets of arbitrarily large finite mass. -/
noncomputable def junk (d : ℕ) : Measure (Rd d × Option ℝ) :=
  (Measure.dirac (0 : Rd d)).prod ((volume : Measure ℝ).map some)

lemma measurableSet_image_some {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (some '' A : Set (Option ℝ)) := by
  show MeasurableSet (some ⁻¹' (some '' A))
  rwa [Set.preimage_image_eq _ (Option.some_injective ℝ)]

lemma junk_apply (d : ℕ) (t : ℝ) :
    junk d (Set.univ ×ˢ (some '' Set.Ioo 0 t)) = ENNReal.ofReal t := by
  rw [junk, Measure.prod_prod, Measure.map_apply measurable_some'
    (measurableSet_image_some measurableSet_Ioo), Set.preimage_image_eq _ (Option.some_injective ℝ)]
  simp

lemma tvDist_junk (d : ℕ) (C : Measure (Rd d × Option ℝ)) [IsFiniteMeasure C] :
    tvDist C (junk d) = 0 := by
  apply Real.iSup_of_not_bddAbove
  rintro ⟨M, hM⟩
  set t : ℝ := M + (C Set.univ).toReal + 1
  have hmeas : MeasurableSet (Set.univ ×ˢ (some '' Set.Ioo (0:ℝ) t) : Set (Rd d × Option ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_image_some measurableSet_Ioo)
  have h := hM ⟨⟨_, hmeas⟩, rfl⟩
  simp only at h
  rw [junk_apply] at h
  have h0 : 0 ≤ M := le_trans (abs_nonneg _) (hM ⟨⟨∅, MeasurableSet.empty⟩, rfl⟩)
  have ht : 0 ≤ t := by positivity
  rw [ENNReal.toReal_ofReal ht] at h
  have hC : (C (Set.univ ×ˢ (some '' Set.Ioo (0:ℝ) t))).toReal ≤ (C Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have := neg_abs_le ((C (Set.univ ×ˢ (some '' Set.Ioo (0:ℝ) t))).toReal - t)
  linarith

lemma coverNum_le_one_of_finite (d : ℕ) (γ : ℝ) (H : Set (Measure (Rd d × Option ℝ)))
    (hH : ∀ C ∈ H, IsFiniteMeasure C) : coverNum tvDistE γ H ≤ 1 := by
  unfold coverNum
  refine le_trans (iInf₂_le ({junk d} : Finset _) ?_) (by simp)
  intro C hC
  refine ⟨junk d, Finset.mem_singleton_self _, ?_⟩
  haveI := hH C hC
  rw [tvDistE, tvDist_junk]
  simp

lemma one_le_coverNum {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) {H : Set α}
    (hne : H.Nonempty) : 1 ≤ coverNum dist γ H := by
  unfold coverNum
  refine le_iInf₂ fun C hC => ?_
  obtain ⟨h, hh⟩ := hne
  obtain ⟨c, hc, -⟩ := hC h hh
  exact_mod_cast Finset.card_pos.2 ⟨c, hc⟩

lemma coverNum_le_card {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) {H : Set α} (C : Finset α)
    (hC : ∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ) : coverNum dist γ H ≤ C.card :=
  iInf₂_le C hC

end LB

namespace LB2
open L41 TVL L46 LB

/-- Unit-interval uniform density `1_{[a, a+1)}`. -/
noncomputable def qa (a : ℝ) : ℝ → ℝ := (Set.Ico a (a + 1)).indicator 1

lemma qa_ofReal (a : ℝ) : (fun t => ENNReal.ofReal (qa a t)) = (Set.Ico a (a + 1)).indicator 1 := by
  funext t
  by_cases ht : t ∈ Set.Ico a (a + 1) <;> simp [qa, ht]

lemma qa_density (a : ℝ) : IsProbDensity (qa a) := by
  refine ⟨measurable_const.indicator measurableSet_Ico, fun t => ?_, ?_⟩
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · rw [qa_ofReal, lintegral_indicator_one measurableSet_Ico]; simp

lemma noiseLaw_qa (a : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    noiseLaw (qa a) A = volume (A ∩ Set.Ico a (a + 1)) := by
  rw [noiseLaw, qa_ofReal, withDensity_indicator_one measurableSet_Ico,
    Measure.restrict_apply hA]

/-- the set `{y | y - z ∈ [a, a+1)}` -/
def W (a z : ℝ) : Set ℝ := {y | y - z ∈ Set.Ico a (a + 1)}

lemma measurableSet_W (a z : ℝ) : MeasurableSet (W a z) :=
  (measurable_id.sub_const z) measurableSet_Ico

lemma symmDiff_sub (a z z' : ℝ) (hzz : z ≤ z') :
    (W a z \ W a z') ∪ (W a z' \ W a z) ⊆
      Set.Ico (a + z) (a + z') ∪ Set.Ico (a + z + 1) (a + z' + 1) := by
  rintro y (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · simp only [W, Set.mem_setOf_eq, Set.mem_Ico, not_and, not_lt] at h1 h2
    simp only [Set.mem_union, Set.mem_Ico]
    by_cases h : y - z' < a
    · left; constructor <;> linarith
    · right; have := h2 (by linarith); constructor <;> linarith
  · simp only [W, Set.mem_setOf_eq, Set.mem_Ico, not_and, not_lt] at h1 h2
    simp only [Set.mem_union, Set.mem_Ico]
    by_cases h : y - z < a
    · left; constructor <;> linarith
    · right; have := h2 (by linarith); constructor <;> linarith

lemma qa_lip (a : ℝ) : TranslationLipschitz 2 (qa a) := by
  intro z z'
  wlog hzz : z ≤ z' generalizing z z'
  · have := this z' z (le_of_not_ge hzz)
    calc _ = ∫⁻ y, ENNReal.ofReal |qa a (y - z') - qa a (y - z)| := by
          congr 1; funext y; rw [abs_sub_comm]
      _ ≤ _ := this
      _ = _ := by rw [abs_sub_comm]
  have hpt : ∀ y, ENNReal.ofReal |qa a (y - z) - qa a (y - z')| =
      ((W a z \ W a z') ∪ (W a z' \ W a z)).indicator 1 y := by
    intro y
    have e1 : qa a (y - z) = (W a z).indicator 1 y := rfl
    have e2 : qa a (y - z') = (W a z').indicator 1 y := rfl
    rw [e1, e2]
    by_cases h1 : y ∈ W a z <;> by_cases h2 : y ∈ W a z' <;>
      simp [Set.indicator, h1, h2]
  simp_rw [hpt]
  have hmeas : MeasurableSet ((W a z \ W a z') ∪ (W a z' \ W a z)) :=
    ((measurableSet_W a z).diff (measurableSet_W a z')).union
      ((measurableSet_W a z').diff (measurableSet_W a z))
  rw [lintegral_indicator_one hmeas]
  calc volume ((W a z \ W a z') ∪ (W a z' \ W a z))
      ≤ volume (Set.Ico (a + z) (a + z') ∪ Set.Ico (a + z + 1) (a + z' + 1)) :=
        measure_mono (symmDiff_sub a z z' hzz)
    _ ≤ volume (Set.Ico (a + z) (a + z')) + volume (Set.Ico (a + z + 1) (a + z' + 1)) :=
        measure_union_le _ _
    _ = ENNReal.ofReal (2 * |z - z'|) := by
        rw [Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith),
          abs_sub_comm, abs_of_nonneg (by linarith)]
        congr 1; ring

end LB2

namespace LB3
open L41 TVL L46 LB LB2

noncomputable def nl : Measure ℝ := noiseLaw (qa 0)

instance nl_isProb : IsProbabilityMeasure nl := ⟨noiseLaw_univ (qa_density 0)⟩

noncomputable def μ0 : Measure (Rd 0 × ℝ) := (Measure.dirac (0 : Rd 0)).prod nl

instance μ0_isProb : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance

def s0 : Rd 0 → ℝ → ℝ := fun _ _ => 0
def s1 : Rd 0 → ℝ → ℝ := fun _ _ => 1

def F0 : Set (Rd 0 → ℝ) := {0}
open Classical in
noncomputable def SF : Finset (Rd 0 → ℝ → ℝ) := {s0, s1}
def S0 : Set (Rd 0 → ℝ → ℝ) := ↑SF
def D0 : Set (Measure (Rd 0)) := {Measure.dirac 0}
def Q0 : Set (ℝ → ℝ) := {qa 0}

lemma mem_S0_0 : s0 ∈ S0 := by classical simp [S0, SF]
lemma mem_S0_1 : s1 ∈ S0 := by classical simp [S0, SF]

lemma S0_cases {s : Rd 0 → ℝ → ℝ} (hs : s ∈ S0) : s = s0 ∨ s = s1 := by
  classical
  simpa [S0, SF] using hs

lemma isSelector_const (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : IsSelector (fun (_ : Rd 0) (_ : ℝ) => c) :=
  ⟨measurable_const, fun _ _ => ⟨h0, h1⟩⟩

lemma hcl0 : ClassesWF F0 S0 D0 Q0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf; rw [F0, Set.mem_singleton_iff] at hf; subst hf; exact measurable_const
  · intro s hs
    rcases S0_cases hs with rfl | rfl
    · exact isSelector_const 0 le_rfl zero_le_one
    · exact isSelector_const 1 zero_le_one le_rfl
  · intro ν hν; rw [D0, Set.mem_singleton_iff] at hν; subst hν; infer_instance
  · intro q hq; rw [Q0, Set.mem_singleton_iff] at hq; subst hq; exact qa_density 0

lemma wf_of_cart {F : Set (Rd 0 → ℝ)} {S : Set (Rd 0 → ℝ → ℝ)} {D : Set (Measure (Rd 0))}
    {Q : Set (ℝ → ℝ)} (hcl : ClassesWF F S D Q) {θ : Tuple (Rd 0)} (hθ : θ ∈ cartesian F S D Q) :
    θ.WellFormed :=
  ⟨hcl.1 _ hθ.1, hcl.2.1 _ hθ.2.1, hcl.2.2.1 _ hθ.2.2.1, hcl.2.2.2 _ hθ.2.2.2⟩

lemma cover_ne_top {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) (C : Finset α)
    (hd : ∀ c ∈ C, dist c c ≤ ENNReal.ofReal γ) : coverNum dist γ (↑C : Set α) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (coverNum_le_card dist γ C fun h hh => ⟨h, hh, hd h hh⟩)

lemma tvDist_self_le {α : Type*} [MeasurableSpace α] (ν : Measure α) {γ : ℝ} (hγ : 0 ≤ γ) :
    tvDistE ν ν ≤ ENNReal.ofReal γ := by
  unfold tvDistE
  apply ENNReal.ofReal_le_ofReal
  exact tvDist_le fun E _ => by simp [hγ]

lemma map_fst_μ0 : μ0.map Prod.fst = Measure.dirac 0 := by
  rw [μ0, Measure.map_fst_prod]; simp

lemma map_snd_μ0 : μ0.map Prod.snd = nl := by
  rw [μ0, Measure.map_snd_prod]; simp

lemma jointLaw_eq : jointLaw (0 : Rd 0 → ℝ) (Measure.dirac 0) (qa 0) = μ0 := by
  have : (fun p : Rd 0 × ℝ => (p.1, (0 : Rd 0 → ℝ) p.1 + p.2)) = id := by
    funext p; simp
  rw [jointLaw, this, Measure.map_id]; rfl

lemma hA1 : Assumption1 F0 D0 Q0 μ0 1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν hν A _; rw [D0, Set.mem_singleton_iff] at hν; subst hν
    rw [map_fst_μ0]; simp
  · intro q hq A _; rw [Q0, Set.mem_singleton_iff] at hq; subst hq
    rw [map_snd_μ0]; simp [nl]
  · intro q hq; rw [Q0, Set.mem_singleton_iff] at hq; subst hq; exact qa_lip 0
  · intro f hf ν hν q hq A _
    rw [F0, Set.mem_singleton_iff] at hf; rw [D0, Set.mem_singleton_iff] at hν
    rw [Q0, Set.mem_singleton_iff] at hq; subst hf hν hq
    rw [jointLaw_eq]; simp

noncomputable def θ0 : Tuple (Rd 0) := ⟨0, s0, Measure.dirac 0, qa 0⟩
noncomputable def θ1 : Tuple (Rd 0) := ⟨0, s1, Measure.dirac 0, qa 0⟩

lemma θ0_mem : θ0 ∈ cartesian F0 S0 D0 Q0 := ⟨rfl, mem_S0_0, rfl, rfl⟩
lemma θ1_mem : θ1 ∈ cartesian F0 S0 D0 Q0 := ⟨rfl, mem_S0_1, rfl, rfl⟩

lemma law_N (θ : Tuple (Rd 0)) (h : θ.WellFormed) :
    θ.law {z | z.2 ≠ none} = ∫⁻ p, ENNReal.ofReal (θ.kernel p) ∂(θ.D.prod volume) := by
  have e := obsPart_apply θ.law (E := Set.univ) MeasurableSet.univ
  rw [Set.preimage_univ, Set.univ_inter] at e
  rw [← e, obsPart_law θ h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

lemma law0 : θ0.law {z | z.2 ≠ none} = 0 := by
  rw [law_N θ0 (wf_of_cart hcl0 θ0_mem)]
  simp [Tuple.kernel, obsKernel, θ0, s0]

lemma law1 : θ1.law {z | z.2 ≠ none} = 1 := by
  rw [law_N θ1 (wf_of_cart hcl0 θ1_mem)]
  have hk : (fun p : Rd 0 × ℝ => ENNReal.ofReal (θ1.kernel p)) =
      fun p => ENNReal.ofReal (qa 0 p.2) := by
    funext p; simp [Tuple.kernel, obsKernel, θ1, s1]
  rw [hk, lintegral_prod (fun p : Rd 0 × ℝ => ENNReal.ofReal (qa 0 p.2))
    (((qa_density 0).1.comp measurable_snd).ennreal_ofReal.aemeasurable)]
  show ∫⁻ x, ∫⁻ y, ENNReal.ofReal (qa 0 y) ∂volume ∂(Measure.dirac (0 : Rd 0)) = 1
  rw [lintegral_dirac]
  exact (qa_density 0).2.2

lemma tv_ge : 1 ≤ tvDist θ1.law θ0.law := by
  haveI := isFiniteMeasure_law θ1 (wf_of_cart hcl0 θ1_mem)
  haveI := isFiniteMeasure_law θ0 (wf_of_cart hcl0 θ0_mem)
  have := le_tvDist θ1.law θ0.law (measurableSet_N (X := Rd 0))
  rw [law0, law1] at this
  simpa using this

lemma tv_tri {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] : tvDist μ ρ ≤ tvDist μ ν + tvDist ν ρ :=
  tvDist_le fun _ hE => (abs_sub_le _ _ _).trans (add_le_add (le_tvDist μ ν hE) (le_tvDist ν ρ hE))

end LB3

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.LB2 SelectionBiasReg.LB3 in
theorem solution : ¬ (∀ {d : ℕ} (ε σ η LQ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hη : 0 < η) (hη1 : η < 1) (hL : 0 < LQ) (μ : Measure (Rd d × ℝ))
    [IsProbabilityMeasure μ] (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (hF : coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F ≠ ⊤)
    (hS : coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S ≠ ⊤)
    (hD : coverNum tvDistE (η / 24 * ε) D ≠ ⊤)
    (hQ : coverNum tvDistQ (η * ε / 48) Q ≠ ⊤)
    (hA1 : Assumption1 F D Q μ σ LQ) (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q),
    ∃ N : Finset (Tuple (Rd d)), (↑N : Set (Tuple (Rd d))) ⊆ Θ ∧
      (N.card : ℕ∞) ≤ coverNum tvDistE ε (Tuple.law '' cartesian F S D Q) ∧
      (N.card : ℕ∞) ≤ coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F *
        coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S *
        coverNum tvDistE (η / 24 * ε) D * coverNum tvDistQ (η * ε / 48) Q ∧
      ∀ θ ∈ Θ, ∃ θ' ∈ N, tvDist θ.law θ'.law ≤ 2 * ε) := by
  intro h
  have hF : coverNum (l1Dist (μ0.map Prod.fst)) (1 * (1/2) / (24 * 2) * (1/8)) F0 ≠ ⊤ := by
    have : F0 = ↑({0} : Finset (Rd 0 → ℝ)) := by simp [F0]
    rw [this]; exact cover_ne_top _ _ _ fun c _ => by simp [l1Dist]
  have hS : coverNum (l1DistSel μ0) (1 ^ 2 * (1/2) * (1/8) / 12) S0 ≠ ⊤ :=
    cover_ne_top _ _ _ fun c _ => by simp [l1DistSel]
  have hD : coverNum tvDistE (1/2 / 24 * (1/8)) D0 ≠ ⊤ := by
    have : D0 = ↑({Measure.dirac 0} : Finset (Measure (Rd 0))) := by simp [D0]
    rw [this]; exact cover_ne_top _ _ _ fun c _ => tvDist_self_le c (by norm_num)
  have hQ : coverNum tvDistQ (1/2 * (1/8) / 48) Q0 ≠ ⊤ := by
    have : Q0 = ↑({qa 0} : Finset (ℝ → ℝ)) := by simp [Q0]
    rw [this]; exact cover_ne_top _ _ _ fun c _ => tvDist_self_le _ (by norm_num)
  obtain ⟨N, hNΘ, hcard, -, hcov⟩ := h (d := 0) (1/8) 1 (1/2) 2 (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) μ0 F0 S0 D0 Q0 hcl0
    hF hS hD hQ hA1 (cartesian F0 S0 D0 Q0) subset_rfl
  have hle : (N.card : ℕ∞) ≤ 1 := hcard.trans (LB.coverNum_le_one_of_finite 0 _ _ (by
    rintro C ⟨θ, hθ, rfl⟩; exact L41.isFiniteMeasure_law θ (wf_of_cart hcl0 hθ)))
  have hN1 : N.card ≤ 1 := by exact_mod_cast hle
  obtain ⟨a, ha, h1⟩ := hcov θ1 θ1_mem
  obtain ⟨b, hb, h0⟩ := hcov θ0 θ0_mem
  have hab : a = b := Finset.card_le_one.1 hN1 a ha b hb
  subst hab
  have wa := wf_of_cart hcl0 (hNΘ ha)
  haveI := L41.isFiniteMeasure_law a wa
  haveI := L41.isFiniteMeasure_law θ1 (wf_of_cart hcl0 θ1_mem)
  haveI := L41.isFiniteMeasure_law θ0 (wf_of_cart hcl0 θ0_mem)
  have := tv_tri θ1.law a.law θ0.law
  rw [TVL.tvDist_comm a.law θ0.law] at this
  have := tv_ge
  linarith
