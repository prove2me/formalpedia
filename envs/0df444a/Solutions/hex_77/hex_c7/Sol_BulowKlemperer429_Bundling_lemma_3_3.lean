-- Prove2me | solution 1 for BulowKlemperer429.Bundling.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:18:49.405094+00:00
-- url     : https://prove2.me/submissions/1d049446-fb9b-42d5-8fb5-bd631bddaf01

import Mathlib
import Definitions.hex_11.hex_2d.Def_BulowKlemperer429_Bundling_Variation
open MeasureTheory
set_option autoImplicit false
namespace BK_L33
open BulowKlemperer429.Bundling
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def hyb (s : Finset ι) (v v' : ι → ℝ) : ι → ℝ := fun i => if i ∈ s then v' i else v i
lemma measurable_hyb (s : Finset ι) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) => hyb s p.1 p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i ∈ s
  · simp only [hyb, hi, if_true]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [hyb, hi, if_false]; exact (measurable_pi_apply i).comp measurable_fst
lemma hyb_insert (s : Finset ι) (j : ι) (v v' : ι → ℝ) :
    hyb (insert j s) v v' = Function.update (hyb s v v') j (v' j) := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hyb]
  · simp [hyb, hij, Function.update_of_ne hij]
lemma hyb_update (s : Finset ι) (j : ι) (hj : j ∉ s) (v v' : ι → ℝ) (x : ℝ) :
    hyb s v (Function.update v' j x) = hyb s v v' := by
  funext i
  by_cases hi : i ∈ s
  · have : i ≠ j := fun h => hj (h ▸ hi)
    simp [hyb, hi, Function.update_of_ne this]
  · simp [hyb, hi]
variable (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
lemma mp_update (j : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 j p.2)
      ((Measure.pi ν).prod (ν j)) (Measure.pi ν) := by
  refine ⟨measurable_update' (a := j), ?_⟩
  symm
  refine Measure.pi_eq fun A hA => ?_
  rw [Measure.map_apply (measurable_update' (a := j)) (MeasurableSet.univ_pi hA)]
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 j p.2) ⁻¹' (Set.univ.pi A)
      = (Set.univ.pi (Function.update A j Set.univ)) ×ˢ (A j) := by
    ext ⟨v, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hij : i = j
      · subst hij; simp
      · have := h i; rw [Function.update_of_ne hij] at this
        rw [Function.update_of_ne hij]; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hij : i = j
      · subst hij; simpa using h2
      · have := h1 i; rw [Function.update_of_ne hij] at this
        rw [Function.update_of_ne hij]; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ν i (A i)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => ν i (Function.update A j Set.univ i))
      (Finset.mem_univ j)]
  have : ∏ x ∈ Finset.univ.erase j, ν x (Function.update A j Set.univ x)
      = ∏ x ∈ Finset.univ.erase j, ν x (A x) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]
  simp only [Function.update_self, measure_univ, one_mul]
  ring
lemma mp_hyb (s : Finset ι) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => hyb s p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  refine ⟨measurable_hyb s, ?_⟩
  symm
  refine Measure.pi_eq fun A hA => ?_
  rw [Measure.map_apply (measurable_hyb s) (MeasurableSet.univ_pi hA)]
  have hpre : (fun p : (ι → ℝ) × (ι → ℝ) => hyb s p.1 p.2) ⁻¹' (Set.univ.pi A)
      = (Set.univ.pi (fun i => if i ∈ s then Set.univ else A i)) ×ˢ
        (Set.univ.pi (fun i => if i ∈ s then A i else Set.univ)) := by
    ext ⟨v, v'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, hyb]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i ∈ s <;> simp [hi] <;>
        simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ s
      · simpa [hi] using h2 i
      · simpa [hi] using h1 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hi]
lemma step (s : Finset ι) (j : ι) (hj : j ∉ s) (f : (ι → ℝ) → ℝ → ENNReal)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p, f (hyb s p.1 p.2) (p.2 j) ∂((Measure.pi ν).prod (Measure.pi ν))
      = ∫⁻ W, ∫⁻ x, f W x ∂(ν j) ∂(Measure.pi ν) := by
  have hm1 : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => f (hyb s p.1 p.2) (p.2 j)) :=
    hf.comp ((measurable_hyb s).prodMk ((measurable_pi_apply j).comp measurable_snd))
  rw [lintegral_prod _ hm1.aemeasurable]
  have inner : ∀ v : ι → ℝ, ∫⁻ v', f (hyb s v v') (v' j) ∂(Measure.pi ν)
      = ∫⁻ v', ∫⁻ x, f (hyb s v v') x ∂(ν j) ∂(Measure.pi ν) := by
    intro v
    have hg : Measurable (fun v' : ι → ℝ => f (hyb s v v') (v' j)) :=
      hm1.comp (measurable_const.prodMk measurable_id)
    rw [← (mp_update ν j).lintegral_comp hg]
    have hg2 : Measurable (fun p : (ι → ℝ) × ℝ =>
        f (hyb s v (Function.update p.1 j p.2)) ((Function.update p.1 j p.2) j)) :=
      hg.comp (measurable_update' (a := j))
    rw [lintegral_prod _ hg2.aemeasurable]
    refine lintegral_congr fun v' => lintegral_congr fun x => ?_
    simp only [hyb_update s j hj, Function.update_self]
  simp_rw [inner]
  have hF : Measurable (fun W : ι → ℝ => ∫⁻ x, f W x ∂(ν j)) := hf.lintegral_prod_right'
  have := (mp_hyb ν s).lintegral_comp hF
  rw [← this, lintegral_prod (fun a : (ι → ℝ) × (ι → ℝ) => ∫⁻ x, f (hyb s a.1 a.2) x ∂(ν j))
    (hF.comp (measurable_hyb s)).aemeasurable]
noncomputable def T (h : (ι → ℝ) → ℝ) (j : ι) : ENNReal :=
  ∫⁻ W, ∫⁻ x, ‖h W - h (Function.update W j x)‖ₑ ∂(ν j) ∂(Measure.pi ν)
lemma induct (h : (ι → ℝ) → ℝ) (hm : Measurable h) (s : Finset ι) :
    ∫⁻ p, ‖h p.1 - h (hyb s p.1 p.2)‖ₑ ∂((Measure.pi ν).prod (Measure.pi ν))
      ≤ ∑ j ∈ s, T ν h j := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ p : (ι → ℝ) × (ι → ℝ), hyb ∅ p.1 p.2 = p.1 := fun p => by
      funext i; simp [hyb]
    simp [h0]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have htri : ∀ p : (ι → ℝ) × (ι → ℝ), ‖h p.1 - h (hyb (insert j s) p.1 p.2)‖ₑ ≤
        ‖h (hyb s p.1 p.2) - h (Function.update (hyb s p.1 p.2) j (p.2 j))‖ₑ +
        ‖h p.1 - h (hyb s p.1 p.2)‖ₑ := by
      intro p
      rw [hyb_insert, add_comm]
      calc ‖h p.1 - h (Function.update (hyb s p.1 p.2) j (p.2 j))‖ₑ
          = ‖(h p.1 - h (hyb s p.1 p.2)) +
              (h (hyb s p.1 p.2) - h (Function.update (hyb s p.1 p.2) j (p.2 j)))‖ₑ := by
            congr 1; ring
        _ ≤ _ := enorm_add_le _ _
    refine (lintegral_mono htri).trans ?_
    have hmA : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
        ‖h (hyb s p.1 p.2) - h (Function.update (hyb s p.1 p.2) j (p.2 j))‖ₑ) := by
      have : Measurable (Function.uncurry
          (fun (W : ι → ℝ) (x : ℝ) => ‖h W - h (Function.update W j x)‖ₑ)) :=
        ((hm.comp measurable_fst).sub (hm.comp (measurable_update' (a := j)))).enorm
      exact this.comp ((measurable_hyb s).prodMk ((measurable_pi_apply j).comp measurable_snd))
    rw [lintegral_add_left hmA]
    refine add_le_add (le_of_eq ?_) ih
    have hf : Measurable (Function.uncurry
        (fun (W : ι → ℝ) (x : ℝ) => ‖h W - h (Function.update W j x)‖ₑ)) :=
      ((hm.comp measurable_fst).sub (hm.comp (measurable_update' (a := j)))).enorm
    exact step ν s j hj (fun W x => ‖h W - h (Function.update W j x)‖ₑ) hf
noncomputable def T' (h : (ι → ℝ) → ℝ) (j : ι) : ENNReal :=
  ∫⁻ W, ∫⁻ z, ‖h (Function.update W j z.1) - h (Function.update W j z.2)‖ₑ
    ∂((ν j).prod (ν j)) ∂(Measure.pi ν)
lemma T'_eq (h : (ι → ℝ) → ℝ) (hm : Measurable h) (j : ι) : T' ν h j = T ν h j := by
  unfold T' T
  have hG : Measurable (Function.uncurry
      (fun (W : ι → ℝ) (x : ℝ) => ‖h W - h (Function.update W j x)‖ₑ)) :=
    ((hm.comp measurable_fst).sub (hm.comp (measurable_update' (a := j)))).enorm
  have hGW : Measurable (fun W : ι → ℝ => ∫⁻ x, ‖h W - h (Function.update W j x)‖ₑ ∂(ν j)) :=
    hG.lintegral_prod_right'
  rw [← (mp_update ν j).lintegral_comp hGW]
  rw [lintegral_prod (fun a : (ι → ℝ) × ℝ =>
      ∫⁻ x, ‖h (Function.update a.1 j a.2) - h (Function.update (Function.update a.1 j a.2) j x)‖ₑ ∂(ν j))
    (hGW.comp (measurable_update' (a := j))).aemeasurable]
  refine lintegral_congr fun W => ?_
  have hm2 : Measurable (fun z : ℝ × ℝ =>
      ‖h (Function.update W j z.1) - h (Function.update W j z.2)‖ₑ) := by
    have hu : Measurable (fun x : ℝ => Function.update W j x) :=
      measurable_update' (a := j) |>.comp (measurable_const.prodMk measurable_id)
    exact ((hm.comp (hu.comp measurable_fst)).sub (hm.comp (hu.comp measurable_snd))).enorm
  rw [lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [Function.update_idem, Function.update_self]
lemma T_lt_top (h : (ι → ℝ) → ℝ) (hm : Measurable h) (hint : Integrable h (Measure.pi ν))
    (j : ι) : T ν h j < ⊤ := by
  unfold T
  have hb : ∀ W x, ‖h W - h (Function.update W j x)‖ₑ ≤ ‖h W‖ₑ + ‖h (Function.update W j x)‖ₑ :=
    fun W x => enorm_sub_le
  have hu : Measurable (fun p : (ι → ℝ) × ℝ => ‖h (Function.update p.1 j p.2)‖ₑ) :=
    (hm.comp (measurable_update' (a := j))).enorm
  calc ∫⁻ W, ∫⁻ x, ‖h W - h (Function.update W j x)‖ₑ ∂(ν j) ∂(Measure.pi ν)
      ≤ ∫⁻ W, ∫⁻ x, (‖h W‖ₑ + ‖h (Function.update W j x)‖ₑ) ∂(ν j) ∂(Measure.pi ν) :=
        lintegral_mono fun W => lintegral_mono fun x => hb W x
    _ = ∫⁻ W, (‖h W‖ₑ + ∫⁻ x, ‖h (Function.update W j x)‖ₑ ∂(ν j)) ∂(Measure.pi ν) := by
        refine lintegral_congr fun W => ?_
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ W, ‖h W‖ₑ ∂(Measure.pi ν) +
          ∫⁻ W, ∫⁻ x, ‖h (Function.update W j x)‖ₑ ∂(ν j) ∂(Measure.pi ν) := by
        rw [lintegral_add_left hm.enorm]
    _ = ∫⁻ W, ‖h W‖ₑ ∂(Measure.pi ν) + ∫⁻ W, ‖h W‖ₑ ∂(Measure.pi ν) := by
        congr 1
        rw [← lintegral_prod _ hu.aemeasurable, (mp_update ν j).lintegral_comp hm.enorm]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hint.2, hint.2⟩
lemma variation_eq {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (h : α → ℝ)
    (hm : Measurable h) :
    variation μ h = (∫⁻ z, ‖h z.1 - h z.2‖ₑ ∂(μ.prod μ)).toReal / 2 := by
  unfold variation
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => abs_nonneg _)]
  · simp_rw [Real.enorm_eq_ofReal_abs]
  · exact ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).abs.aestronglyMeasurable
lemma variation_congr {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (h1 h2 : α → ℝ) (he : h1 =ᵐ[μ] h2) : variation μ h1 = variation μ h2 := by
  unfold variation
  congr 1
  refine integral_congr_ae ?_
  have e1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp he
  have e2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp he
  filter_upwards [e1, e2] with z hz1 hz2
  simp only [Function.comp] at hz1 hz2
  rw [hz1, hz2]
lemma core (h : (ι → ℝ) → ℝ) (hm : Measurable h) (hint : Integrable h (Measure.pi ν)) :
    variation (Measure.pi ν) h ≤
      ∑ j, ∫ v, variation (ν j) (fun x => h (Function.update v j x)) ∂Measure.pi ν := by
  have hI := induct ν h hm Finset.univ
  have huniv : ∀ p : (ι → ℝ) × (ι → ℝ), hyb Finset.univ p.1 p.2 = p.2 := by
    intro p; funext i; simp [hyb]
  simp_rw [huniv] at hI
  have hfin : ∀ j, T ν h j ≠ ⊤ := fun j => (T_lt_top ν h hm hint j).ne
  have hR : ∀ j, ∫ v, variation (ν j) (fun x => h (Function.update v j x)) ∂Measure.pi ν
      = (T ν h j).toReal / 2 := by
    intro j
    rw [← T'_eq ν h hm j]
    have hu : ∀ v : ι → ℝ, Measurable (fun x : ℝ => Function.update v j x) := fun v =>
      measurable_update' (a := j) |>.comp (measurable_const.prodMk measurable_id)
    simp_rw [fun v => variation_eq (ν j) (fun x => h (Function.update v j x)) (hm.comp (hu v))]
    rw [integral_div]
    congr 1
    have hF : Measurable (Function.uncurry fun (v : ι → ℝ) (z : ℝ × ℝ) =>
        ‖h (Function.update v j z.1) - h (Function.update v j z.2)‖ₑ) := by
      have h1 : Measurable (fun q : (ι → ℝ) × (ℝ × ℝ) => Function.update q.1 j q.2.1) :=
        (measurable_update' (a := j)).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 : Measurable (fun q : (ι → ℝ) × (ℝ × ℝ) => Function.update q.1 j q.2.2) :=
        (measurable_update' (a := j)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact ((hm.comp h1).sub (hm.comp h2)).enorm
    have hL : Measurable (fun v : ι → ℝ => ∫⁻ z, ‖h (Function.update v j z.1) -
        h (Function.update v j z.2)‖ₑ ∂((ν j).prod (ν j))) := hF.lintegral_prod_right'
    unfold T'
    refine integral_toReal hL.aemeasurable ?_
    refine ae_lt_top hL ?_
    have := hfin j
    rwa [← T'_eq ν h hm j] at this
  simp_rw [hR]
  rw [variation_eq _ h hm, ← Finset.sum_div, ← ENNReal.toReal_sum (fun j _ => hfin j)]
  gcongr
  exact ENNReal.sum_ne_top.2 fun j _ => hfin j
end BK_L33
open BulowKlemperer429.Bundling in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (h : (ι → ℝ) → ℝ) (hint : Integrable h (Measure.pi ν)) :
    variation (Measure.pi ν) h ≤
      ∑ j, ∫ v, variation (ν j) (fun x => h (Function.update v j x)) ∂Measure.pi ν := by
  set h' := hint.1.mk h with hh'
  have hm : Measurable h' := hint.1.stronglyMeasurable_mk.measurable
  have he : h =ᵐ[Measure.pi ν] h' := hint.1.ae_eq_mk
  have hint' : Integrable h' (Measure.pi ν) := hint.congr he
  rw [BK_L33.variation_congr _ h h' he]
  have hR : ∀ j, ∫ v, variation (ν j) (fun x => h (Function.update v j x)) ∂Measure.pi ν
      = ∫ v, variation (ν j) (fun x => h' (Function.update v j x)) ∂Measure.pi ν := by
    intro j
    refine integral_congr_ae ?_
    have e := (BK_L33.mp_update ν j).quasiMeasurePreserving.ae_eq_comp he
    have e2 := Measure.ae_ae_of_ae_prod e
    filter_upwards [e2] with v hv
    exact BK_L33.variation_congr _ _ _ hv
  simp_rw [hR]
  exact BK_L33.core ν h' hm hint'
