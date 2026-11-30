-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.local_view_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:31:30.855977+00:00
-- url     : https://prove2.me/submissions/4f9017b6-2293-4b73-9ac8-14fc68bcf030

import Definitions.hex_f7.hex_2c.Def_AutomaticSelfReduction_Lifting_Canon
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.LVL
open AutomaticSelfReduction.Lifting
theorem finUnif_isProb {a : ℕ} (ha : 0 < a) : IsProbabilityMeasure (finUnif a) := by
  constructor
  simp only [finUnif, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, smul_eq_mul, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast ha.ne') (ENNReal.natCast_ne_top a)
theorem ctreeMeasure_zero (a p : ℕ) : ctreeMeasure a p 0 = Measure.dirac () := rfl
theorem ctreeMeasure_succ (a p L : ℕ) : ctreeMeasure a p (L + 1) =
    ((tapeMeasure.prod (finUnif a)).prod
      (Measure.pi fun _ : Fin a => ctreeMeasure p a L) : Measure ((Tape × Fin a) × (Fin a → CTree p a L))) := rfl
theorem ctree_isProb : ∀ (L : ℕ) {a p : ℕ}, 0 < a → 0 < p → IsProbabilityMeasure (ctreeMeasure a p L)
  | 0, a, p, _, _ => by
    rw [ctreeMeasure_zero]; exact (inferInstance : IsProbabilityMeasure (Measure.dirac (() : Unit)))
  | L + 1, a, p, ha, hp => by
    have := finUnif_isProb ha
    have := ctree_isProb L hp ha
    rw [ctreeMeasure_succ]
    exact (inferInstance : IsProbabilityMeasure (((tapeMeasure.prod (finUnif a)).prod
      (Measure.pi fun _ : Fin a => ctreeMeasure p a L) : Measure ((Tape × Fin a) × (Fin a → CTree p a L)))))
def spread {a : ℕ} {C : Type*} (σ : Equiv.Perm (Fin a)) (k : Fin a) (J : C)
    (Y : {n : Fin a // n ≠ k} → C) : Fin a → C :=
  fun m => if h : m = σ.symm k then J else
    Y ⟨σ m, fun he => h (by rw [← he, Equiv.symm_apply_apply])⟩
theorem spread_measurable {a : ℕ} {C : Type*} [MeasurableSpace C] (σ : Equiv.Perm (Fin a))
    (k : Fin a) :
    Measurable (fun x : C × ({n : Fin a // n ≠ k} → C) => spread σ k x.1 x.2) := by
  refine measurable_pi_lambda _ (fun m => ?_)
  unfold spread
  by_cases h : m = σ.symm k
  · simp only [h, dite_true]; exact measurable_fst
  · simp only [h, dite_false]; exact (measurable_pi_apply _).comp measurable_snd
theorem spread_mp {a : ℕ} {C : Type*} [MeasurableSpace C] (σ : Equiv.Perm (Fin a)) (k : Fin a)
    (ν : Measure C) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x : C × ({n : Fin a // n ≠ k} → C) => spread σ k x.1 x.2)
      (ν.prod (Measure.pi fun _ => ν)) (Measure.pi fun _ : Fin a => ν) := by
  refine ⟨spread_measurable σ k, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (spread_measurable σ k) (MeasurableSet.univ_pi hs)]
  have hset : (fun x : C × ({n : Fin a // n ≠ k} → C) => spread σ k x.1 x.2) ⁻¹'
      Set.univ.pi s = s (σ.symm k) ×ˢ Set.univ.pi (fun n : {n : Fin a // n ≠ k} => s (σ.symm n.1)) := by
    ext ⟨J, Y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_, fun n => ?_⟩
      · have := h (σ.symm k); simpa [spread] using this
      · have := h (σ.symm n.1)
        have hn : σ.symm n.1 ≠ σ.symm k := fun he => n.2 (σ.symm.injective he)
        simp only [spread, hn, dite_false] at this
        convert this using 2
        ext; simp
    · rintro ⟨h1, h2⟩ m
      unfold spread
      by_cases hm : m = σ.symm k
      · simp only [hm, dite_true]; exact h1
      · simp only [hm, dite_false]
        have := h2 ⟨σ m, fun he => hm (by rw [← he, Equiv.symm_apply_apply])⟩
        simpa using this
  rw [hset, Measure.prod_prod, Measure.pi_pi]
  rw [← (σ.symm).prod_comp (fun m => ν (s m))]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
theorem portMeasure_map_symm {a : ℕ} (k : Fin a) :
    (portMeasure a).map (fun σ : PortOrder a => σ.perm.symm k) = finUnif a := by
  have hcard : 0 < a := Fin.pos k
  rw [Measure.ext_iff_singleton]
  intro i
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton i)]
  set P : Fin a → ENNReal := fun i => portMeasure a ((fun σ : PortOrder a => σ.perm.symm k) ⁻¹' {i})
  have hsymm : ∀ i j, P i = P j := by
    intro i j
    simp only [P, portMeasure]
    rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
    simp only [PMF.uniformOfFintype_apply, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j : Equiv.Perm (Fin a))) _ _ ?_
    intro σ
    simp only [Equiv.coe_mulRight]
    have : ((σ * Equiv.swap i j : Equiv.Perm (Fin a)) : Equiv.Perm (Fin a)).symm k =
        Equiv.swap i j (σ.symm k) := by
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    change (if (σ : Equiv.Perm (Fin a)).symm k = i then _ else _) =
      (if ((σ * Equiv.swap i j : Equiv.Perm (Fin a))).symm k = j then _ else _)
    rw [this]
    by_cases h : (σ : Equiv.Perm (Fin a)).symm k = i
    · simp [h]
    · rw [if_neg h, if_neg]
      intro h2
      apply h
      have := congrArg (Equiv.swap i j) h2
      simpa using this
  have htot : ∑ i, P i = 1 := by
    simp only [P]
    rw [← measure_biUnion_finset (s := Finset.univ) (fun _ _ _ _ h => ?_)
      (fun i _ => measurableSet_singleton _ |>.preimage (measurable_of_countable _))]
    · have : (⋃ i ∈ (Finset.univ : Finset (Fin a)),
          (fun σ : PortOrder a => σ.perm.symm k) ⁻¹' {i}) = Set.univ := by
        ext σ; simp
      rw [this, measure_univ]
    · exact Set.disjoint_left.2 (fun x h1 h2 => h (by simp_all))
  have hval : P i = (a : ENNReal)⁻¹ := by
    have : ∑ j, P j = a * P i := by
      rw [Finset.sum_congr rfl (fun j _ => hsymm j i)]; simp
    rw [htot, mul_comm] at this
    exact ENNReal.eq_inv_of_mul_eq_one_left this.symm
  change P i = _
  rw [hval]
  simp [finUnif]
theorem perm_mp {a : ℕ} {C : Type*} [MeasurableSpace C] (σ : Equiv.Perm (Fin a))
    (ν : Measure C) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun Y : Fin a → C => fun j => Y (σ j))
      (Measure.pi fun _ => ν) (Measure.pi fun _ : Fin a => ν) := by
  have hm : Measurable (fun Y : Fin a → C => fun j => Y (σ j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hset : (fun Y : Fin a → C => fun j => Y (σ j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun n => s (σ.symm n)) := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h n; have := h (σ.symm n); simpa using this
    · intro h j; have := h (σ j); simpa using this
  rw [hset, Measure.pi_pi, ← (σ.symm).prod_comp (fun m => ν (s m))]
theorem core_map {a : ℕ} {C : Type*} [MeasurableSpace C] (k : Fin a) (ν : Measure C)
    [IsProbabilityMeasure ν] :
    (((portMeasure a).prod tapeMeasure).prod (ν.prod (Measure.pi fun _ : {n : Fin a // n ≠ k} => ν))).map
      (fun x : (PortOrder a × Tape) × (C × ({n : Fin a // n ≠ k} → C)) =>
        ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2)) =
      (tapeMeasure.prod (finUnif a)).prod (Measure.pi fun _ : Fin a => ν) := by
  have := finUnif_isProb (Fin.pos k)
  have hF : Measurable (fun x : (PortOrder a × Tape) × (C × ({n : Fin a // n ≠ k} → C)) =>
        ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2)) := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.prodMk (measurable_snd.comp measurable_fst) ?_
      exact (measurable_of_countable (fun σ : PortOrder a => σ.perm.symm k)).comp
        (measurable_fst.comp measurable_fst)
    · have h2 : Measurable (fun y : PortOrder a × (C × ({n : Fin a // n ≠ k} → C)) =>
          spread y.1.perm k y.2.1 y.2.2) :=
        measurable_from_prod_countable_right (fun σ => spread_measurable σ.perm k)
      exact h2.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hP : (((portMeasure a).prod tapeMeasure).map
      (fun y : PortOrder a × Tape => (y.2, y.1.perm.symm k))) = tapeMeasure.prod (finUnif a) := by
    have h1 : Measurable (fun σ : PortOrder a => σ.perm.symm k) := measurable_of_countable _
    have : (fun y : PortOrder a × Tape => (y.2, y.1.perm.symm k)) =
        Prod.swap ∘ (Prod.map (fun σ : PortOrder a => σ.perm.symm k) id) := by
      funext y; rfl
    rw [this, ← Measure.map_map measurable_swap (h1.prodMap measurable_id),
      ← Measure.map_prod_map _ _ h1 measurable_id, portMeasure_map_symm, Measure.map_id,
      Measure.prod_swap]
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hF (hs.prod ht), Measure.prod_apply (hF (hs.prod ht))]
  have hsl : ∀ y : PortOrder a × Tape,
      (ν.prod (Measure.pi fun _ : {n : Fin a // n ≠ k} => ν))
        (Prod.mk y ⁻¹' ((fun x : (PortOrder a × Tape) × (C × ({n : Fin a // n ≠ k} → C)) =>
          ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2)) ⁻¹' s ×ˢ t)) =
      Set.indicator {y : PortOrder a × Tape | (y.2, y.1.perm.symm k) ∈ s}
        (fun _ => (Measure.pi fun _ : Fin a => ν) t) y := by
    intro y
    by_cases hy : (y.2, y.1.perm.symm k) ∈ s
    · rw [Set.indicator_of_mem (show y ∈ {y : PortOrder a × Tape | (y.2, y.1.perm.symm k) ∈ s} from hy)]
      have : Prod.mk y ⁻¹' ((fun x : (PortOrder a × Tape) × (C × ({n : Fin a // n ≠ k} → C)) =>
          ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2)) ⁻¹' s ×ˢ t) =
          (fun x : C × ({n : Fin a // n ≠ k} → C) => spread y.1.perm k x.1 x.2) ⁻¹' t := by
        ext x; simp [hy]
      rw [this, (spread_mp y.1.perm k ν).measure_preimage ht.nullMeasurableSet]
    · rw [Set.indicator_of_notMem (show y ∉ {y : PortOrder a × Tape | (y.2, y.1.perm.symm k) ∈ s} from hy)]
      have : Prod.mk y ⁻¹' ((fun x : (PortOrder a × Tape) × (C × ({n : Fin a // n ≠ k} → C)) =>
          ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2)) ⁻¹' s ×ˢ t) = ∅ := by
        ext x; simp [hy]
      rw [this, measure_empty]
  have hmeas : MeasurableSet {y : PortOrder a × Tape | (y.2, y.1.perm.symm k) ∈ s} :=
    (measurable_snd.prodMk ((measurable_of_countable (fun σ : PortOrder a => σ.perm.symm k)).comp
      measurable_fst)) hs
  have hG : Measurable (fun y : PortOrder a × Tape => (y.2, y.1.perm.symm k)) :=
    measurable_snd.prodMk ((measurable_of_countable (fun σ : PortOrder a => σ.perm.symm k)).comp
      measurable_fst)
  simp_rw [hsl]
  rw [lintegral_indicator_const hmeas, ← hP, Measure.map_apply hG hs, mul_comm]
  rfl
def assemble {a p L : ℕ} (k : Fin a) (pr : Private a) (J : CTree p a L)
    (Y : {n : Fin a // n ≠ k} → CTree p a L) : CTree a p (L + 1) :=
  (((pr.2, pr.1.perm.symm k), spread pr.1.perm k J Y) : (Tape × Fin a) × (Fin a → CTree p a L))
theorem assemble_measurable {a p L : ℕ} (k : Fin a) :
    Measurable (fun x : (Private a × CTree p a L) × ({n : Fin a // n ≠ k} → CTree p a L) =>
      assemble k x.1.1 x.1.2 x.2) := by
  have hF : Measurable (fun x : (PortOrder a × Tape) × (CTree p a L × ({n : Fin a // n ≠ k} → CTree p a L)) =>
        ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2)) := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.prodMk (measurable_snd.comp measurable_fst) ?_
      exact (measurable_of_countable (fun σ : PortOrder a => σ.perm.symm k)).comp
        (measurable_fst.comp measurable_fst)
    · have h2 : Measurable (fun y : PortOrder a × (CTree p a L × ({n : Fin a // n ≠ k} → CTree p a L)) =>
          spread y.1.perm k y.2.1 y.2.2) :=
        measurable_from_prod_countable_right (fun σ => spread_measurable σ.perm k)
      exact h2.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hF.comp (MeasurableEquiv.prodAssoc).measurable
theorem assemble_map {a p L : ℕ} (k : Fin a) [IsProbabilityMeasure (ctreeMeasure p a L)] :
    ((((privateMeasure a).prod (ctreeMeasure p a L)).prod
        (Measure.pi fun _ : {n : Fin a // n ≠ k} => ctreeMeasure p a L)).map
      (fun x => assemble k x.1.1 x.1.2 x.2)) = ctreeMeasure a p (L + 1) := by
  have hF : Measurable (fun x : (PortOrder a × Tape) × (CTree p a L × ({n : Fin a // n ≠ k} → CTree p a L)) =>
        ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2)) := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.prodMk (measurable_snd.comp measurable_fst) ?_
      exact (measurable_of_countable (fun σ : PortOrder a => σ.perm.symm k)).comp
        (measurable_fst.comp measurable_fst)
    · have h2 : Measurable (fun y : PortOrder a × (CTree p a L × ({n : Fin a // n ≠ k} → CTree p a L)) =>
          spread y.1.perm k y.2.1 y.2.2) :=
        measurable_from_prod_countable_right (fun σ => spread_measurable σ.perm k)
      exact h2.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 := measurePreserving_prodAssoc (privateMeasure a) (ctreeMeasure p a L)
    (Measure.pi fun _ : {n : Fin a // n ≠ k} => ctreeMeasure p a L)
  have h2 : MeasurePreserving (fun x : (PortOrder a × Tape) × (CTree p a L × ({n : Fin a // n ≠ k} → CTree p a L)) =>
        ((x.1.2, x.1.1.perm.symm k), spread x.1.1.perm k x.2.1 x.2.2))
      ((privateMeasure a).prod ((ctreeMeasure p a L).prod
        (Measure.pi fun _ : {n : Fin a // n ≠ k} => ctreeMeasure p a L)))
      ((tapeMeasure.prod (finUnif a)).prod (Measure.pi fun _ : Fin a => ctreeMeasure p a L)) :=
    ⟨hF, core_map k (ctreeMeasure p a L)⟩
  exact (h2.comp h1).map_eq
theorem root_measurable {a : ℕ} {C : Type*} [MeasurableSpace C] :
    Measurable (fun x : Private a × (Fin a → C) => (x.1.2, fun j => x.2 (x.1.1.perm j))) := by
  refine (measurable_snd.comp measurable_fst).prodMk ?_
  have : Measurable (fun y : PortOrder a × (Fin a → C) => fun j => y.2 (y.1.perm j)) :=
    measurable_from_prod_countable_right (fun σ => (perm_mp_meas σ.perm))
  exact this.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
where perm_mp_meas (σ : Equiv.Perm (Fin a)) : Measurable (fun Y : Fin a → C => fun j => Y (σ j)) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply _)
theorem root_map {a : ℕ} {C : Type*} [MeasurableSpace C] (ν : Measure C) [IsProbabilityMeasure ν] :
    (((privateMeasure a).prod (Measure.pi fun _ : Fin a => ν)).map
      (fun x : Private a × (Fin a → C) => (x.1.2, fun j => x.2 (x.1.1.perm j)))) =
      tapeMeasure.prod (Measure.pi fun _ : Fin a => ν) := by
  have hF := root_measurable (a := a) (C := C)
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hF (hs.prod ht), Measure.prod_apply (hF (hs.prod ht))]
  have hsl : ∀ y : Private a,
      (Measure.pi fun _ : Fin a => ν)
        (Prod.mk y ⁻¹' ((fun x : Private a × (Fin a → C) => (x.1.2, fun j => x.2 (x.1.1.perm j))) ⁻¹'
          s ×ˢ t)) = Set.indicator {y : Private a | y.2 ∈ s} (fun _ => (Measure.pi fun _ : Fin a => ν) t) y := by
    intro y
    by_cases hy : y.2 ∈ s
    · rw [Set.indicator_of_mem (show y ∈ {y : Private a | y.2 ∈ s} from hy)]
      have : Prod.mk y ⁻¹' ((fun x : Private a × (Fin a → C) => (x.1.2, fun j => x.2 (x.1.1.perm j))) ⁻¹'
          s ×ˢ t) = (fun Y : Fin a → C => fun j => Y (y.1.perm j)) ⁻¹' t := by
        ext x; simp [hy]
      rw [this, (perm_mp y.1.perm ν).measure_preimage ht.nullMeasurableSet]
    · rw [Set.indicator_of_notMem (show y ∉ {y : Private a | y.2 ∈ s} from hy)]
      have : Prod.mk y ⁻¹' ((fun x : Private a × (Fin a → C) => (x.1.2, fun j => x.2 (x.1.1.perm j))) ⁻¹'
          s ×ˢ t) = ∅ := by
        ext x; simp [hy]
      rw [this, measure_empty]
  simp_rw [hsl]
  rw [lintegral_indicator_const (show MeasurableSet {y : Private a | y.2 ∈ s} from measurable_snd hs),
    mul_comm]
  congr 1
  unfold privateMeasure
  rw [show {y : PortOrder a × Tape | y.2 ∈ s} = Set.univ ×ˢ s by ext; simp, Measure.prod_prod,
    measure_univ, one_mul]
end AutomaticSelfReduction.Lifting.LVL
open MeasureTheory ProbabilityTheory
namespace AutomaticSelfReduction.Lifting.LVL
section Blocks
variable {V : Type*} [Fintype V] {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  (P : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (P v)] [∀ v, Nonempty (X v)]
theorem pair_law {C D : Type*} [MeasurableSpace C] [MeasurableSpace D]
    (S T : Set V) (hST : Disjoint S T) (f : (∀ v, X v) → C) (g : (∀ v, X v) → D)
    (hf : Measurable f) (hg : Measurable g) (hfS : DependsOn f S)
    (hgT : DependsOn g T) :
    (Measure.pi P).map (fun ξ => (f ξ, g ξ)) =
      ((Measure.pi P).map f).prod ((Measure.pi P).map g) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ S)
  have he := measurePreserving_piEquivPiSubtypeProd P (· ∈ S)
  obtain ⟨ξ0⟩ : Nonempty (∀ v, X v) := inferInstance
  let f' : (∀ v : {v // v ∈ S}, X v) → C := fun a => f (e.symm (a, (e ξ0).2))
  let g' : (∀ v : {v // ¬ v ∈ S}, X v) → D := fun b => g (e.symm ((e ξ0).1, b))
  have hf' : Measurable f' :=
    hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hg' : Measurable g' :=
    hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hfe : f = f' ∘ Prod.fst ∘ e := by
    funext ξ; apply hfS; intro v hv
    simp [f', e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hv]
  have hge : g = g' ∘ Prod.snd ∘ e := by
    funext ξ; apply hgT; intro v hv
    have : v ∉ S := fun h => Set.disjoint_left.1 hST h hv
    simp [g', e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, this]
  have h1 : (fun ξ => (f ξ, g ξ)) = Prod.map f' g' ∘ e := by
    funext ξ; rw [hfe, hge]; rfl
  have hmf : (Measure.pi P).map f = (Measure.pi fun i : {v // v ∈ S} => P i).map f' := by
    rw [hfe, show f' ∘ Prod.fst ∘ e = (f' ∘ Prod.fst) ∘ e from rfl,
      ← Measure.map_map (hf'.comp measurable_fst) e.measurable, he.map_eq,
      ← Measure.map_map hf' measurable_fst, Measure.map_fst_prod]
    simp
  have hmg : (Measure.pi P).map g = (Measure.pi fun i : {v // ¬ v ∈ S} => P i).map g' := by
    rw [hge, show g' ∘ Prod.snd ∘ e = (g' ∘ Prod.snd) ∘ e from rfl,
      ← Measure.map_map (hg'.comp measurable_snd) e.measurable, he.map_eq,
      ← Measure.map_map hg' measurable_snd, Measure.map_snd_prod]
    simp
  rw [hmf, hmg, h1, ← Measure.map_map (hf'.prodMap hg') e.measurable, he.map_eq,
    ← Measure.map_prod_map _ _ hf' hg']
theorem pair_set (S T : Set V) (hST : Disjoint S T) (A B : Set (∀ v, X v))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAS : ∀ ξ ξ' : ∀ v, X v, (∀ v ∈ S, ξ v = ξ' v) → (ξ ∈ A ↔ ξ' ∈ A))
    (hBT : ∀ ξ ξ' : ∀ v, X v, (∀ v ∈ T, ξ v = ξ' v) → (ξ ∈ B ↔ ξ' ∈ B)) :
    Measure.pi P (A ∩ B) = Measure.pi P A * Measure.pi P B := by
  classical
  let f : (∀ v, X v) → Bool := fun ξ => if ξ ∈ A then true else false
  let g : (∀ v, X v) → Bool := fun ξ => if ξ ∈ B then true else false
  have hf : Measurable f := Measurable.ite hA measurable_const measurable_const
  have hg : Measurable g := Measurable.ite hB measurable_const measurable_const
  have hfS : DependsOn f S := by
    intro x y h; simp only [f]; rw [if_congr (hAS x y h) rfl rfl]
  have hgT : DependsOn g T := by
    intro x y h; simp only [g]; rw [if_congr (hBT x y h) rfl rfl]
  have key := congrArg (fun m : Measure (Bool × Bool) => m ({true} ×ˢ {true}))
    (pair_law P S T hST f g hf hg hfS hgT)
  rw [Measure.map_apply (hf.prodMk hg) (MeasurableSet.singleton _ |>.prod (MeasurableSet.singleton _)),
    Measure.prod_prod, Measure.map_apply hf (MeasurableSet.singleton _),
    Measure.map_apply hg (MeasurableSet.singleton _)] at key
  have e1 : (fun ξ => (f ξ, g ξ)) ⁻¹' ({true} ×ˢ {true}) = A ∩ B := by
    ext ξ; by_cases h1 : ξ ∈ A <;> by_cases h2 : ξ ∈ B <;> simp [f, g, h1, h2]
  have e2 : f ⁻¹' {true} = A := by ext ξ; by_cases h1 : ξ ∈ A <;> simp [f, h1]
  have e3 : g ⁻¹' {true} = B := by ext ξ; by_cases h1 : ξ ∈ B <;> simp [g, h1]
  rw [e1, e2, e3] at key
  exact key
theorem family_law {I : Type*} [Fintype I] {C : I → Type*} [∀ i, MeasurableSpace (C i)]
    (S : I → Set V) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (ψ : ∀ i, (∀ v, X v) → C i) (hψ : ∀ i, Measurable (ψ i))
    (hdep : ∀ i, DependsOn (ψ i) (S i)) :
    (Measure.pi P).map (fun ξ i => ψ i ξ) = Measure.pi (fun i => (Measure.pi P).map (ψ i)) := by
  classical
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hψ i).aemeasurable)).1 ?_
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F sets hsets
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.prod_insert hj, Finset.set_biInter_insert]
    rw [← ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi))]
    refine pair_set P (S j) (⋃ i ∈ F, S i) ?_ _ _ ?_ ?_ ?_ ?_
    · rw [Set.disjoint_iUnion₂_right]
      intro i hi; exact hS (fun h => hj (h ▸ hi))
    · exact hψ j (hsets j (Finset.mem_insert_self _ _))
    · exact Finset.measurableSet_biInter _
        (fun i hi => hψ i (hsets i (Finset.mem_insert_of_mem hi)))
    · intro ξ ξ' h; simp only [Set.mem_preimage]; rw [hdep j h]
    · intro ξ ξ' h
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [hdep i (fun v hv => h v (Set.mem_biUnion hi hv))]
end Blocks
end AutomaticSelfReduction.Lifting.LVL
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.LVL
open AutomaticSelfReduction.Lifting
def croot {a p L : ℕ} (R : CTree a p (L + 1)) : Tape × Fin a :=
  (R : (Tape × Fin a) × (Fin a → CTree p a L)).1
def cch {a p L : ℕ} (R : CTree a p (L + 1)) (m : Fin a) : CTree p a L :=
  (R : (Tape × Fin a) × (Fin a → CTree p a L)).2 m
def mkS {a p t : ℕ} (x : State a p t) (f : Fin a → Fin p × State p a t) : State a p (t + 1) :=
  ((x, f) : State a p t × (Fin a → Fin p × State p a t))
def sfst {a p t : ℕ} (W : State a p (t + 1)) : State a p t :=
  (W : State a p t × (Fin a → Fin p × State p a t)).1
theorem mkS_eq {a p t : ℕ} {x x' : State a p t} {f f' : Fin a → Fin p × State p a t}
    (h1 : x = x') (h2 : ∀ m, f m = f' m) : mkS x f = mkS x' f' := by
  rw [h1, funext h2]
theorem sfst_mkS {a p t : ℕ} (x : State a p t) (f : Fin a → Fin p × State p a t) :
    sfst (mkS x f) = x := rfl
theorem croot_assemble {a p L : ℕ} (k : Fin a) (pr : Private a) (J : CTree p a L)
    (Y : {n : Fin a // n ≠ k} → CTree p a L) :
    croot (assemble k pr J Y) = (pr.2, pr.1.perm.symm k) := rfl
theorem cch_assemble {a p L : ℕ} (k : Fin a) (pr : Private a) (J : CTree p a L)
    (Y : {n : Fin a // n ≠ k} → CTree p a L) (m : Fin a) :
    cch (assemble k pr J Y) m = spread pr.1.perm k J Y m := rfl
theorem spread_ne {a : ℕ} {C : Type*} (σ : Equiv.Perm (Fin a)) (k : Fin a) (J : C)
    (Y : {n : Fin a // n ≠ k} → C) (m : Fin a) (hm : m ≠ σ.symm k) :
    spread σ k J Y m = Y ⟨σ m, fun he => hm (by rw [← he, Equiv.symm_apply_apply])⟩ := by
  unfold spread; rw [dif_neg hm]
theorem trunc_zero' {a p : ℕ} (R : CTree a p 1) : trunc 0 R = () := rfl
theorem trunc_succ' {a p L : ℕ} (R : CTree a p (L + 2)) :
    croot (trunc (L + 1) R) = croot R ∧ ∀ m, cch (trunc (L + 1) R) m = trunc L (cch R m) :=
  ⟨rfl, fun _ => rfl⟩
theorem dsp_zero' {a p : ℕ} (W : State p a 0) (q : Fin p) (R : CTree a p 2) :
    dsp 0 W q R = mkS (a := a) (p := p) (t := 0) ((croot R).1 : State a p 0) (fun m => if m = (croot R).2 then (q, W) else
      ((croot (cch R m)).2, ((croot (cch R m)).1 : State p a 0))) := rfl
theorem dsp_succ' {a p t : ℕ} (W : State p a (t + 1)) (q : Fin p) (R : CTree a p (t + 3)) :
    dsp (t + 1) W q R = mkS (dsp t (sfst W) q (trunc (t + 2) R)) (fun m =>
      if m = (croot R).2 then (q, W) else
      ((croot (cch R m)).2, dsp t (sfst (dsp t (sfst W) q (trunc (t + 2) R))) m (cch R m))) := rfl
def Sim : {a p : ℕ} → (L : ℕ) → CTree a p L → CTree a p L → Prop
  | _, _, 0, _, _ => True
  | _, _, L + 1, R, R' => croot R = croot R' ∧ ∀ m, m ≠ (croot R).2 → Sim L (cch R m) (cch R' m)
theorem sim_succ {a p L : ℕ} (R R' : CTree a p (L + 1)) :
    Sim (L + 1) R R' ↔ croot R = croot R' ∧ ∀ m, m ≠ (croot R).2 → Sim L (cch R m) (cch R' m) :=
  Iff.rfl
theorem sim_trunc : ∀ (L : ℕ) {a p : ℕ} (R R' : CTree a p (L + 1)), Sim (L + 1) R R' →
    Sim L (trunc L R) (trunc L R')
  | 0, _, _, _, _, _ => trivial
  | L + 1, _, _, R, R', h => by
    rw [sim_succ] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨by rw [(trunc_succ' R).1, (trunc_succ' R').1, h1], fun m hm => ?_⟩
    rw [(trunc_succ' R).2, (trunc_succ' R').2]
    rw [(trunc_succ' R).1] at hm
    exact sim_trunc L _ _ (h2 m hm)
theorem dsp_sim : ∀ (t : ℕ) {a p : ℕ} (W : State p a t) (q : Fin p) (R R' : CTree a p (t + 2)),
    Sim (t + 2) R R' → dsp t W q R = dsp t W q R'
  | 0, a, p, W, q, R, R', h => by
    rw [sim_succ] at h
    obtain ⟨h1, h2⟩ := h
    rw [dsp_zero', dsp_zero']
    refine mkS_eq (by rw [h1]) fun m => ?_
    by_cases hm : m = (croot R).2
    · rw [if_pos hm, if_pos (h1 ▸ hm)]
    · rw [if_neg hm, if_neg (h1 ▸ hm)]
      have := (h2 m hm).1
      rw [this]
  | t + 1, a, p, W, q, R, R', h => by
    have h' := h
    rw [sim_succ] at h
    obtain ⟨h1, h2⟩ := h
    rw [dsp_succ', dsp_succ']
    have hme : dsp t (sfst W) q (trunc (t + 2) R) = dsp t (sfst W) q (trunc (t + 2) R') :=
      dsp_sim t _ _ _ _ (sim_trunc (t + 2) R R' h')
    refine mkS_eq hme fun m => ?_
    by_cases hm : m = (croot R).2
    · rw [if_pos hm, if_pos (h1 ▸ hm)]
    · rw [if_neg hm, if_neg (h1 ▸ hm), hme]
      have h3 := h2 m hm
      rw [sim_succ] at h3
      rw [h3.1, dsp_sim t _ _ _ _ (h2 m hm)]
theorem sim_trans : ∀ (L : ℕ) {a p : ℕ} (R R' R'' : CTree a p L), Sim L R R' → Sim L R' R'' →
    Sim L R R''
  | 0, _, _, _, _, _, _, _ => trivial
  | L + 1, _, _, R, R', R'', h, h' => by
    rw [sim_succ] at h h' ⊢
    refine ⟨h.1.trans h'.1, fun m hm => sim_trans L _ _ _ (h.2 m hm) (h'.2 m (h.1 ▸ hm))⟩
theorem rsp_zero' {a p : ℕ} (tp : Tape) (ch : Fin a → CTree p a 1) :
    rsp 0 tp ch = mkS (a := a) (p := p) (t := 0) (tp : State a p 0)
      (fun j => ((croot (ch j)).2, ((croot (ch j)).1 : State p a 0))) := rfl
theorem rsp_succ' {a p t : ℕ} (tp : Tape) (ch : Fin a → CTree p a (t + 2)) :
    rsp (t + 1) tp ch = mkS (rsp t tp (fun j => trunc (t + 1) (ch j))) (fun j =>
      ((croot (ch j)).2, dsp t (sfst (rsp t tp (fun j => trunc (t + 1) (ch j)))) j (ch j))) := rfl
theorem rstate_zero' {a p : ℕ} (tp : Tape) (ch : Fin a → CTree p a 2) :
    rstate 0 tp ch = (tp : State a p 0) := rfl
theorem rstate_succ' {a p t : ℕ} (tp : Tape) (ch : Fin a → CTree p a (t + 3)) :
    rstate (t + 1) tp ch = rsp t tp (fun j => trunc (t + 1) (trunc (t + 2) (ch j))) := rfl
section Graph
variable {n Δ δ : ℕ} (G : Instance n Δ δ)
abbrev JW (Δ δ : ℕ) : Type := (L : ℕ) → CTree δ Δ L
abbrev JB (Δ δ : ℕ) : Type := (L : ℕ) → CTree Δ δ L
def XV : Fin G.nW ⊕ Fin G.nB → Type
  | Sum.inl _ => Private Δ × JW Δ δ
  | Sum.inr _ => Private δ × JB Δ δ
instance instXV : ∀ v, MeasurableSpace (XV G v)
  | Sum.inl _ => (inferInstance : MeasurableSpace (Private Δ × JW Δ δ))
  | Sum.inr _ => (inferInstance : MeasurableSpace (Private δ × JB Δ δ))
abbrev Xi : Type := ∀ v, XV G v
def xW (ξ : Xi G) (w : Fin G.nW) : Private Δ × JW Δ δ := ξ (Sum.inl w)
def xB (ξ : Xi G) (b : Fin G.nB) : Private δ × JB Δ δ := ξ (Sum.inr b)
mutual
def PsiW (ξ : Xi G) : (L : ℕ) → Fin G.nW → Fin Δ → CTree Δ δ L
  | 0, _, _ => ()
  | L + 1, w, k => assemble k (xW G ξ w).1 ((xW G ξ w).2 L)
      (fun nn => PsiB ξ L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2)
def PsiB (ξ : Xi G) : (L : ℕ) → Fin G.nB → Fin δ → CTree δ Δ L
  | 0, _, _ => ()
  | L + 1, b, j => assemble j (xB G ξ b).1 ((xB G ξ b).2 L)
      (fun nn => PsiW ξ L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2)
end
theorem PsiW_succ (ξ : Xi G) (L : ℕ) (w : Fin G.nW) (k : Fin Δ) :
    PsiW G ξ (L + 1) w k = assemble k (xW G ξ w).1 ((xW G ξ w).2 L)
      (fun nn => PsiB G ξ L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2) := by
  rw [PsiW]
theorem PsiB_succ (ξ : Xi G) (L : ℕ) (b : Fin G.nB) (j : Fin δ) :
    PsiB G ξ (L + 1) b j = assemble j (xB G ξ b).1 ((xB G ξ b).2 L)
      (fun nn => PsiW G ξ L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2) := by
  rw [PsiB]
theorem sim_trunc_Psi (ξ : Xi G) : ∀ L : ℕ,
    (∀ w k, Sim L (trunc L (PsiW G ξ (L + 1) w k)) (PsiW G ξ L w k)) ∧
    (∀ b j, Sim L (trunc L (PsiB G ξ (L + 1) b j)) (PsiB G ξ L b j))
  | 0 => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | L + 1 => by
    obtain ⟨ihW, ihB⟩ := sim_trunc_Psi ξ L
    constructor
    · intro w k
      rw [sim_succ, (trunc_succ' _).1, PsiW_succ, PsiW_succ]
      refine ⟨rfl, fun m hm => ?_⟩
      rw [(trunc_succ' _).2, cch_assemble, cch_assemble]
      rw [croot_assemble] at hm
      rw [spread_ne _ _ _ _ _ hm, spread_ne _ _ _ _ _ hm]
      exact ihB _ _
    · intro b j
      rw [sim_succ, (trunc_succ' _).1, PsiB_succ, PsiB_succ]
      refine ⟨rfl, fun m hm => ?_⟩
      rw [(trunc_succ' _).2, cch_assemble, cch_assemble]
      rw [croot_assemble] at hm
      rw [spread_ne _ _ _ _ _ hm, spread_ne _ _ _ _ _ hm]
      exact ihW _ _
theorem croot_PsiW (ξ : Xi G) (L : ℕ) (w : Fin G.nW) (k : Fin Δ) :
    croot (PsiW G ξ (L + 1) w k) = ((xW G ξ w).1.2, (xW G ξ w).1.1.perm.symm k) := by
  rw [PsiW_succ, croot_assemble]
theorem croot_PsiB (ξ : Xi G) (L : ℕ) (b : Fin G.nB) (j : Fin δ) :
    croot (PsiB G ξ (L + 1) b j) = ((xB G ξ b).1.2, (xB G ξ b).1.1.perm.symm j) := by
  rw [PsiB_succ, croot_assemble]
variable {S : Type}
theorem states_succ_W (ω : Rand S G) (t : ℕ) (w : Fin G.nW) :
    (states G ω (t + 1)).1 w = mkS ((states G ω t).1 w) (fun i =>
      ((ω.2.2 (G.edge (w, (ω.2.1 w).1.perm i)).1).1.perm.symm (G.edge (w, (ω.2.1 w).1.perm i)).2,
        (states G ω t).2 (G.edge (w, (ω.2.1 w).1.perm i)).1)) := rfl
theorem states_succ_B (ω : Rand S G) (t : ℕ) (b : Fin G.nB) :
    (states G ω (t + 1)).2 b = mkS ((states G ω t).2 b) (fun j =>
      ((ω.2.1 (G.edge.symm (b, (ω.2.2 b).1.perm j)).1).1.perm.symm
          (G.edge.symm (b, (ω.2.2 b).1.perm j)).2,
        (states G ω t).1 (G.edge.symm (b, (ω.2.2 b).1.perm j)).1)) := rfl
theorem corr (ω : Rand S G) (ξ : Xi G) (hW : ∀ w, (xW G ξ w).1 = ω.2.1 w)
    (hB : ∀ b, (xB G ξ b).1 = ω.2.2 b) : ∀ t : ℕ,
    (∀ w k, (states G ω (t + 1)).1 w = dsp t ((states G ω t).2 (G.edge (w, k)).1)
        ((ω.2.2 (G.edge (w, k)).1).1.perm.symm (G.edge (w, k)).2) (PsiW G ξ (t + 2) w k)) ∧
    (∀ b j, (states G ω (t + 1)).2 b = dsp t ((states G ω t).1 (G.edge.symm (b, j)).1)
        ((ω.2.1 (G.edge.symm (b, j)).1).1.perm.symm (G.edge.symm (b, j)).2) (PsiB G ξ (t + 2) b j))
  | 0 => by
    constructor
    · intro w k
      rw [states_succ_W, dsp_zero', croot_PsiW, hW w]
      refine mkS_eq rfl fun i => ?_
      by_cases hi : i = (ω.2.1 w).1.perm.symm k
      · rw [if_pos hi]
        have : (ω.2.1 w).1.perm i = k := by rw [hi]; simp
        rw [this]
      · rw [if_neg hi, PsiW_succ, cch_assemble, hW w, spread_ne _ _ _ _ _ hi, croot_PsiB, hB]
        rfl
    · intro b j
      rw [states_succ_B, dsp_zero', croot_PsiB, hB b]
      refine mkS_eq rfl fun i => ?_
      by_cases hi : i = (ω.2.2 b).1.perm.symm j
      · rw [if_pos hi]
        have : (ω.2.2 b).1.perm i = j := by rw [hi]; simp
        rw [this]
      · rw [if_neg hi, PsiB_succ, cch_assemble, hB b, spread_ne _ _ _ _ _ hi, croot_PsiW, hW]
        rfl
  | t + 1 => by
    obtain ⟨ihW, ihB⟩ := corr ω ξ hW hB t
    constructor
    · intro w k
      rw [states_succ_W, dsp_succ']
      have hme : dsp t (sfst ((states G ω (t + 1)).2 (G.edge (w, k)).1))
          ((ω.2.2 (G.edge (w, k)).1).1.perm.symm (G.edge (w, k)).2)
          (trunc (t + 2) (PsiW G ξ (t + 3) w k)) = (states G ω (t + 1)).1 w := by
        rw [dsp_sim t _ _ _ _ ((sim_trunc_Psi G ξ (t + 2)).1 w k)]
        exact (ihW w k).symm
      rw [hme]
      refine mkS_eq rfl fun i => ?_
      rw [croot_PsiW, hW w]
      by_cases hi : i = (ω.2.1 w).1.perm.symm k
      · rw [if_pos hi]
        have : (ω.2.1 w).1.perm i = k := by rw [hi]; simp
        rw [this]
      · rw [if_neg hi, PsiW_succ, cch_assemble, hW w, spread_ne _ _ _ _ _ hi, croot_PsiB, hB]
        have h2 := ihB (G.edge (w, (ω.2.1 w).1.perm i)).1 (G.edge (w, (ω.2.1 w).1.perm i)).2
        simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h2
        rw [h2]
        rfl
    · intro b j
      rw [states_succ_B, dsp_succ']
      have hme : dsp t (sfst ((states G ω (t + 1)).1 (G.edge.symm (b, j)).1))
          ((ω.2.1 (G.edge.symm (b, j)).1).1.perm.symm (G.edge.symm (b, j)).2)
          (trunc (t + 2) (PsiB G ξ (t + 3) b j)) = (states G ω (t + 1)).2 b := by
        rw [dsp_sim t _ _ _ _ ((sim_trunc_Psi G ξ (t + 2)).2 b j)]
        exact (ihB b j).symm
      rw [hme]
      refine mkS_eq rfl fun i => ?_
      rw [croot_PsiB, hB b]
      by_cases hi : i = (ω.2.2 b).1.perm.symm j
      · rw [if_pos hi]
        have : (ω.2.2 b).1.perm i = j := by rw [hi]; simp
        rw [this]
      · rw [if_neg hi, PsiB_succ, cch_assemble, hB b, spread_ne _ _ _ _ _ hi, croot_PsiW, hW]
        have h2 := ihW (G.edge.symm (b, (ω.2.2 b).1.perm i)).1 (G.edge.symm (b, (ω.2.2 b).1.perm i)).2
        simp only [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
        rw [h2]
        rfl
theorem root_rsp (ω : Rand S G) (ξ : Xi G) (hW : ∀ w, (xW G ξ w).1 = ω.2.1 w)
    (hB : ∀ b, (xB G ξ b).1 = ω.2.2 b) (b : Fin G.nB) : ∀ (t : ℕ) (ch : Fin δ → CTree Δ δ (t + 1)),
    (∀ j, Sim (t + 1) (ch j) (PsiW G ξ (t + 1) (G.edge.symm (b, (ω.2.2 b).1.perm j)).1
      (G.edge.symm (b, (ω.2.2 b).1.perm j)).2)) →
    (states G ω (t + 1)).2 b = rsp t (ω.2.2 b).2 ch
  | 0, ch, h => by
    rw [states_succ_B, rsp_zero']
    refine mkS_eq rfl fun j => ?_
    have := (h j).1
    rw [this, croot_PsiW, hW]
    rfl
  | t + 1, ch, h => by
    rw [states_succ_B, rsp_succ']
    have hme : rsp t (ω.2.2 b).2 (fun j => trunc (t + 1) (ch j)) = (states G ω (t + 1)).2 b := by
      refine (root_rsp ω ξ hW hB b t _ fun j => ?_).symm
      exact sim_trans _ _ _ _ (sim_trunc _ _ _ (h j)) ((sim_trunc_Psi G ξ (t + 1)).1 _ _)
    rw [hme]
    refine mkS_eq rfl fun j => ?_
    have h1 := (h j).1
    rw [h1, croot_PsiW, hW, dsp_sim t _ _ _ _ (h j)]
    have h2 := (corr G ω ξ hW hB t).1 (G.edge.symm (b, (ω.2.2 b).1.perm j)).1
      (G.edge.symm (b, (ω.2.2 b).1.perm j)).2
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
    rw [h2]
    rfl
theorem root_state (ω : Rand S G) (ξ : Xi G) (hW : ∀ w, (xW G ξ w).1 = ω.2.1 w)
    (hB : ∀ b, (xB G ξ b).1 = ω.2.2 b) (b : Fin G.nB) (t : ℕ) :
    (states G ω t).2 b = rstate t (ω.2.2 b).2 (fun j => PsiW G ξ (t + 2)
      (G.edge.symm (b, (ω.2.2 b).1.perm j)).1 (G.edge.symm (b, (ω.2.2 b).1.perm j)).2) := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [rstate_succ']
    refine root_rsp G ω ξ hW hB b t _ fun j => ?_
    exact sim_trans _ _ _ _ (sim_trunc _ _ _ ((sim_trunc_Psi G ξ (t + 2)).1 _ _))
      ((sim_trunc_Psi G ξ (t + 1)).1 _ _)
end Graph
end AutomaticSelfReduction.Lifting.LVL
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.LVL
open AutomaticSelfReduction.Lifting
theorem ctree_nonempty : ∀ (L : ℕ) {a p : ℕ}, 0 < a → 0 < p → Nonempty (CTree a p L)
  | 0, _, _, _, _ => ⟨(() : Unit)⟩
  | L + 1, a, p, ha, hp => by
    obtain ⟨c⟩ := ctree_nonempty L hp ha
    exact ⟨(((fun _ => false, ⟨0, ha⟩), fun _ => c) : (Tape × Fin a) × (Fin a → CTree p a L))⟩
instance ctreeProb {a p L : ℕ} [Fact (0 < a)] [Fact (0 < p)] :
    IsProbabilityMeasure (ctreeMeasure a p L) := ctree_isProb L Fact.out Fact.out
instance ctreeNe {a p L : ℕ} [Fact (0 < a)] [Fact (0 < p)] : Nonempty (CTree a p L) :=
  ctree_nonempty L Fact.out Fact.out
section Graph
variable {n Δ δ : ℕ} (G : Instance n Δ δ)
mutual
def SubW : ℕ → Fin G.nW → Fin Δ → Set (Fin G.nW ⊕ Fin G.nB)
  | 0, _, _ => ∅
  | L + 1, w, k => insert (Sum.inl w)
      (⋃ nn : {n : Fin Δ // n ≠ k}, SubB L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2)
def SubB : ℕ → Fin G.nB → Fin δ → Set (Fin G.nW ⊕ Fin G.nB)
  | 0, _, _ => ∅
  | L + 1, b, j => insert (Sum.inr b)
      (⋃ nn : {n : Fin δ // n ≠ j}, SubW L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2)
end
mutual
def GoodW : ℕ → Fin G.nW → Fin Δ → Prop
  | 0, _, _ => True
  | L + 1, w, k =>
    (∀ nn : {n : Fin Δ // n ≠ k}, GoodB L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2) ∧
    (Pairwise fun nn nn' : {n : Fin Δ // n ≠ k} =>
      Disjoint (SubB G L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2)
        (SubB G L (G.edge (w, nn'.1)).1 (G.edge (w, nn'.1)).2)) ∧
    Sum.inl w ∉ ⋃ nn : {n : Fin Δ // n ≠ k}, SubB G L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2
def GoodB : ℕ → Fin G.nB → Fin δ → Prop
  | 0, _, _ => True
  | L + 1, b, j =>
    (∀ nn : {n : Fin δ // n ≠ j}, GoodW L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2) ∧
    (Pairwise fun nn nn' : {n : Fin δ // n ≠ j} =>
      Disjoint (SubW G L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2)
        (SubW G L (G.edge.symm (b, nn'.1)).1 (G.edge.symm (b, nn'.1)).2)) ∧
    Sum.inr b ∉ ⋃ nn : {n : Fin δ // n ≠ j}, SubW G L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2
end
theorem SubW_succ (L : ℕ) (w : Fin G.nW) (k : Fin Δ) : SubW G (L + 1) w k = insert (Sum.inl w)
    (⋃ nn : {n : Fin Δ // n ≠ k}, SubB G L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2) := by
  rw [SubW]
theorem SubB_succ (L : ℕ) (b : Fin G.nB) (j : Fin δ) : SubB G (L + 1) b j = insert (Sum.inr b)
    (⋃ nn : {n : Fin δ // n ≠ j}, SubW G L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2) := by
  rw [SubB]
theorem GoodW_succ (L : ℕ) (w : Fin G.nW) (k : Fin Δ) : GoodW G (L + 1) w k ↔
    ((∀ nn : {n : Fin Δ // n ≠ k}, GoodB G L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2) ∧
    (Pairwise fun nn nn' : {n : Fin Δ // n ≠ k} =>
      Disjoint (SubB G L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2)
        (SubB G L (G.edge (w, nn'.1)).1 (G.edge (w, nn'.1)).2)) ∧
    Sum.inl w ∉ ⋃ nn : {n : Fin Δ // n ≠ k}, SubB G L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2) := by
  rw [GoodW]
theorem GoodB_succ (L : ℕ) (b : Fin G.nB) (j : Fin δ) : GoodB G (L + 1) b j ↔
    ((∀ nn : {n : Fin δ // n ≠ j}, GoodW G L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2) ∧
    (Pairwise fun nn nn' : {n : Fin δ // n ≠ j} =>
      Disjoint (SubW G L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2)
        (SubW G L (G.edge.symm (b, nn'.1)).1 (G.edge.symm (b, nn'.1)).2)) ∧
    Sum.inr b ∉ ⋃ nn : {n : Fin δ // n ≠ j}, SubW G L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2) := by
  rw [GoodB]
variable [Fact (0 < Δ)] [Fact (0 < δ)]
noncomputable def PV : ∀ v, Measure (XV G v)
  | Sum.inl _ => ((privateMeasure Δ).prod (Measure.infinitePi fun L => ctreeMeasure δ Δ L) :
      Measure (Private Δ × JW Δ δ))
  | Sum.inr _ => ((privateMeasure δ).prod (Measure.infinitePi fun L => ctreeMeasure Δ δ L) :
      Measure (Private δ × JB Δ δ))
instance PV_prob : ∀ v, IsProbabilityMeasure (PV G v)
  | Sum.inl _ => (inferInstance : IsProbabilityMeasure
      ((privateMeasure Δ).prod (Measure.infinitePi fun L => ctreeMeasure δ Δ L)))
  | Sum.inr _ => (inferInstance : IsProbabilityMeasure
      ((privateMeasure δ).prod (Measure.infinitePi fun L => ctreeMeasure Δ δ L)))
instance XV_ne : ∀ v, Nonempty (XV G v)
  | Sum.inl _ => (inferInstance : Nonempty (Private Δ × JW Δ δ))
  | Sum.inr _ => (inferInstance : Nonempty (Private δ × JB Δ δ))
omit [Fact (0 < Δ)] [Fact (0 < δ)] in
theorem node_law {a p L : ℕ} [Fact (0 < a)] [Fact (0 < p)] (k : Fin a) :
    ((((privateMeasure a).prod (Measure.infinitePi fun L => ctreeMeasure p a L)).prod
        (Measure.pi fun _ : {n : Fin a // n ≠ k} => ctreeMeasure p a L)).map
      (fun x : (Private a × ((L : ℕ) → CTree p a L)) × ({n : Fin a // n ≠ k} → CTree p a L) =>
        assemble k x.1.1 (x.1.2 L) x.2)) = ctreeMeasure a p (L + 1) := by
  have hev : Measurable (fun j : (L : ℕ) → CTree p a L => j L) := measurable_pi_apply L
  have h1 : (fun x : (Private a × ((L : ℕ) → CTree p a L)) × ({n : Fin a // n ≠ k} → CTree p a L) =>
        assemble k x.1.1 (x.1.2 L) x.2) =
      (fun x : (Private a × CTree p a L) × ({n : Fin a // n ≠ k} → CTree p a L) =>
        assemble k x.1.1 x.1.2 x.2) ∘ Prod.map (Prod.map id (fun j => j L)) id := by
    funext x; rfl
  rw [h1, ← Measure.map_map (assemble_measurable k) ((measurable_id.prodMap hev).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_id.prodMap hev) measurable_id,
    ← Measure.map_prod_map _ _ measurable_id hev, Measure.map_id, Measure.map_id,
    Measure.infinitePi_map_eval, assemble_map]
theorem PsiW_zero (ξ : Xi G) (w : Fin G.nW) (k : Fin Δ) : PsiW G ξ 0 w k = () := by rw [PsiW]
theorem PsiB_zero (ξ : Xi G) (b : Fin G.nB) (j : Fin δ) : PsiB G ξ 0 b j = () := by rw [PsiB]
theorem eval_law (v : Fin G.nW ⊕ Fin G.nB) :
    (Measure.pi (PV G)).map (fun ξ : Xi G => ξ v) = PV G v := by
  classical
  rw [show (fun ξ : Xi G => ξ v) = Function.eval v from rfl, Measure.pi_map_eval]
  simp
theorem claim : ∀ L : ℕ,
    (∀ w k, GoodW G L w k → Measurable (fun ξ : Xi G => PsiW G ξ L w k) ∧
      DependsOn (fun ξ : Xi G => PsiW G ξ L w k) (SubW G L w k) ∧
      (Measure.pi (PV G)).map (fun ξ : Xi G => PsiW G ξ L w k) = ctreeMeasure Δ δ L) ∧
    (∀ b j, GoodB G L b j → Measurable (fun ξ : Xi G => PsiB G ξ L b j) ∧
      DependsOn (fun ξ : Xi G => PsiB G ξ L b j) (SubB G L b j) ∧
      (Measure.pi (PV G)).map (fun ξ : Xi G => PsiB G ξ L b j) = ctreeMeasure δ Δ L)
  | 0 => by
    constructor
    · intro w k _
      have h0 : (fun ξ : Xi G => PsiW G ξ 0 w k) = fun _ => (() : CTree Δ δ 0) :=
        funext fun ξ => PsiW_zero G ξ w k
      rw [h0]
      refine ⟨measurable_const, fun _ _ _ => rfl, ?_⟩
      refine (Measure.map_const (Measure.pi (PV G)) (() : CTree Δ δ 0)).trans ?_
      rw [measure_univ, one_smul, ctreeMeasure_zero]
    · intro b j _
      have h0 : (fun ξ : Xi G => PsiB G ξ 0 b j) = fun _ => (() : CTree δ Δ 0) :=
        funext fun ξ => PsiB_zero G ξ b j
      rw [h0]
      refine ⟨measurable_const, fun _ _ _ => rfl, ?_⟩
      refine (Measure.map_const (Measure.pi (PV G)) (() : CTree δ Δ 0)).trans ?_
      rw [measure_univ, one_smul, ctreeMeasure_zero]
  | L + 1 => by
    obtain ⟨ihW, ihB⟩ := claim L
    constructor
    · intro w k hg
      obtain ⟨h1, h2, h3⟩ := (GoodW_succ G L w k).1 hg
      let Y : Xi G → ({n : Fin Δ // n ≠ k} → CTree δ Δ L) :=
        fun ξ nn => PsiB G ξ L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2
      have hYm : Measurable Y := measurable_pi_lambda _ fun nn => (ihB _ _ (h1 nn)).1
      have hYd : DependsOn Y (⋃ nn : {n : Fin Δ // n ≠ k},
          SubB G L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2) := fun ξ ξ' h =>
        funext fun nn => (ihB _ _ (h1 nn)).2.1 (fun v hv => h v (Set.mem_iUnion.2 ⟨nn, hv⟩))
      have hYl : (Measure.pi (PV G)).map Y = Measure.pi fun _ => ctreeMeasure δ Δ L := by
        rw [family_law (PV G) _ h2 (fun nn ξ => PsiB G ξ L (G.edge (w, nn.1)).1 (G.edge (w, nn.1)).2)
          (fun nn => (ihB _ _ (h1 nn)).1) (fun nn => (ihB _ _ (h1 nn)).2.1)]
        congr 1; funext nn; exact (ihB _ _ (h1 nn)).2.2
      have hxm : Measurable (fun ξ : Xi G => xW G ξ w) := measurable_pi_apply (Sum.inl w)
      have hxd : DependsOn (fun ξ : Xi G => xW G ξ w) {Sum.inl w} := fun ξ ξ' h => h _ rfl
      have hFl : (Measure.pi (PV G)).map (fun ξ => (xW G ξ w, Y ξ)) =
          ((privateMeasure Δ).prod (Measure.infinitePi fun L => ctreeMeasure δ Δ L)).prod
            (Measure.pi fun _ => ctreeMeasure δ Δ L) := by
        rw [pair_law (PV G) {Sum.inl w} _ (Set.disjoint_singleton_left.2 h3) _ _ hxm hYm hxd hYd, hYl]
        congr 1
        exact eval_law G (Sum.inl w)
      have hA : Measurable (fun x : (Private Δ × JW Δ δ) × ({n : Fin Δ // n ≠ k} → CTree δ Δ L) =>
          assemble k x.1.1 (x.1.2 L) x.2) :=
        (assemble_measurable k).comp ((measurable_id.prodMap (measurable_pi_apply L)).prodMap
          measurable_id)
      have heq : (fun ξ : Xi G => PsiW G ξ (L + 1) w k) =
          (fun x : (Private Δ × JW Δ δ) × ({n : Fin Δ // n ≠ k} → CTree δ Δ L) =>
            assemble k x.1.1 (x.1.2 L) x.2) ∘ (fun ξ => (xW G ξ w, Y ξ)) := by
        funext ξ; rw [PsiW_succ]; rfl
      rw [heq]
      refine ⟨hA.comp (hxm.prodMk hYm), fun ξ ξ' h => ?_, ?_⟩
      · rw [SubW_succ] at h
        have e1 : xW G ξ w = xW G ξ' w := hxd (fun v hv => h v (Or.inl hv))
        have e2 : Y ξ = Y ξ' := hYd (fun v hv => h v (Or.inr hv))
        simp only [Function.comp_apply]
        rw [e1, e2]
      · rw [← Measure.map_map hA (hxm.prodMk hYm), hFl, node_law]
    · intro b j hg
      obtain ⟨h1, h2, h3⟩ := (GoodB_succ G L b j).1 hg
      let Y : Xi G → ({n : Fin δ // n ≠ j} → CTree Δ δ L) :=
        fun ξ nn => PsiW G ξ L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2
      have hYm : Measurable Y := measurable_pi_lambda _ fun nn => (ihW _ _ (h1 nn)).1
      have hYd : DependsOn Y (⋃ nn : {n : Fin δ // n ≠ j},
          SubW G L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2) := fun ξ ξ' h =>
        funext fun nn => (ihW _ _ (h1 nn)).2.1 (fun v hv => h v (Set.mem_iUnion.2 ⟨nn, hv⟩))
      have hYl : (Measure.pi (PV G)).map Y = Measure.pi fun _ => ctreeMeasure Δ δ L := by
        rw [family_law (PV G) _ h2
          (fun nn ξ => PsiW G ξ L (G.edge.symm (b, nn.1)).1 (G.edge.symm (b, nn.1)).2)
          (fun nn => (ihW _ _ (h1 nn)).1) (fun nn => (ihW _ _ (h1 nn)).2.1)]
        congr 1; funext nn; exact (ihW _ _ (h1 nn)).2.2
      have hxm : Measurable (fun ξ : Xi G => xB G ξ b) := measurable_pi_apply (Sum.inr b)
      have hxd : DependsOn (fun ξ : Xi G => xB G ξ b) {Sum.inr b} := fun ξ ξ' h => h _ rfl
      have hFl : (Measure.pi (PV G)).map (fun ξ => (xB G ξ b, Y ξ)) =
          ((privateMeasure δ).prod (Measure.infinitePi fun L => ctreeMeasure Δ δ L)).prod
            (Measure.pi fun _ => ctreeMeasure Δ δ L) := by
        rw [pair_law (PV G) {Sum.inr b} _ (Set.disjoint_singleton_left.2 h3) _ _ hxm hYm hxd hYd, hYl]
        congr 1
        exact eval_law G (Sum.inr b)
      have hA : Measurable (fun x : (Private δ × JB Δ δ) × ({n : Fin δ // n ≠ j} → CTree Δ δ L) =>
          assemble j x.1.1 (x.1.2 L) x.2) :=
        (assemble_measurable j).comp ((measurable_id.prodMap (measurable_pi_apply L)).prodMap
          measurable_id)
      have heq : (fun ξ : Xi G => PsiB G ξ (L + 1) b j) =
          (fun x : (Private δ × JB Δ δ) × ({n : Fin δ // n ≠ j} → CTree Δ δ L) =>
            assemble j x.1.1 (x.1.2 L) x.2) ∘ (fun ξ => (xB G ξ b, Y ξ)) := by
        funext ξ; rw [PsiB_succ]; rfl
      rw [heq]
      refine ⟨hA.comp (hxm.prodMk hYm), fun ξ ξ' h => ?_, ?_⟩
      · rw [SubB_succ] at h
        have e1 : xB G ξ b = xB G ξ' b := hxd (fun v hv => h v (Or.inl hv))
        have e2 : Y ξ = Y ξ' := hYd (fun v hv => h v (Or.inr hv))
        simp only [Function.comp_apply]
        rw [e1, e2]
      · rw [← Measure.map_map hA (hxm.prodMk hYm), hFl, node_law]
end Graph
end AutomaticSelfReduction.Lifting.LVL
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.LVL
open AutomaticSelfReduction.Lifting SimpleGraph
section Cyc
variable {V : Type*} {Gr : SimpleGraph V}
theorem detour {g : ℕ} (hcyc : ∀ (a : V) (w : Gr.Walk a a), w.IsCycle → g ≤ w.length)
    {x y : V} (hxy : Gr.Adj x y) (w : Gr.Walk x y) (hw : s(x, y) ∉ w.edges) :
    g ≤ w.length + 1 := by
  classical
  have hp := w.bypass_isPath
  have hc : (Walk.cons hxy.symm w.bypass).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp, fun h => hw ?_⟩
    have := w.edges_bypass_subset_edges h
    rwa [Sym2.eq_swap] at this
  have h1 := hcyc _ _ hc
  simp only [Walk.length_cons] at h1
  have := w.length_bypass_le_length
  omega
theorem path_unique {g : ℕ} (hcyc : ∀ (a : V) (w : Gr.Walk a a), w.IsCycle → g ≤ w.length)
    {u v : V} (p q : Gr.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length < g) : p = q := by
  induction p with
  | nil => exact ((Walk.isPath_iff_eq_nil).1 hq).symm
  | @cons u a v h p' ih =>
    cases q with
    | nil => exact absurd ((Walk.isPath_iff_eq_nil).1 hp) (by simp)
    | @cons _ b _ h' q' =>
      by_cases hab : a = b
      · subst hab
        rw [ih q' hp.of_cons hq.of_cons (by simp only [Walk.length_cons] at hlen; omega)]
      · exfalso
        have hu1 : u ∉ p'.support := ((Walk.cons_isPath_iff h p').1 hp).2
        have hu2 : u ∉ q'.support := ((Walk.cons_isPath_iff h' q').1 hq).2
        have hd := detour hcyc h ((Walk.cons h' q').append p'.reverse) ?_
        · simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse] at hd hlen
          omega
        · intro hm
          simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append,
            List.mem_cons, List.mem_reverse] at hm
          rcases hm with (hm | hm) | hm
          · rcases Sym2.eq_iff.1 hm with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact hab h2
            · exact h.ne h2.symm
          · exact hu2 (q'.fst_mem_support_of_mem_edges hm)
          · exact hu1 (p'.fst_mem_support_of_mem_edges hm)
theorem disj_helper {g : ℕ} (hcyc : ∀ (a : V) (w : Gr.Walk a a), w.IsCycle → g ≤ w.length)
    {x y y' v : V} (hy : Gr.Adj x y) (hy' : Gr.Adj x y') (hne : y ≠ y') (q : Gr.Walk y v)
    (q' : Gr.Walk y' v) (hq : q.IsPath) (hq' : q'.IsPath) (hx : x ∉ q.support)
    (hx' : x ∉ q'.support) (hlen : q.length + q'.length + 2 < g) : False := by
  have hP : (Walk.cons hy q).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hq, hx⟩
  have hP' : (Walk.cons hy' q').IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hq', hx'⟩
  have he := path_unique hcyc _ _ hP hP' (by simp only [Walk.length_cons]; omega)
  have hs := congrArg Walk.support he
  simp only [Walk.support_cons, List.cons.injEq, true_and] at hs
  rw [Walk.support_eq_cons q, Walk.support_eq_cons q'] at hs
  exact hne (List.cons.inj hs).1
theorem avoid_helper {g L : ℕ} [DecidableEq V]
    (hcyc : ∀ (a : V) (w : Gr.Walk a a), w.IsCycle → g ≤ w.length)
    {x y z v : V} (hy : Gr.Adj x y) (hz : Gr.Adj x z) (hne : y ≠ z) (q : Gr.Walk y v)
    (hx : x ∉ q.support) (hlen : q.length < L) (hL : L + 1 < g) : z ∉ q.support := by
  intro hm
  have hsub := q.support_takeUntil_subset_support hm
  have hd := detour hcyc hz (Walk.cons hy (q.takeUntil z hm)) ?_
  · have := q.length_takeUntil_le_length hm
    simp only [Walk.length_cons] at hd
    omega
  · intro he
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.1 he with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2.symm
      · exact hy.ne h1
    · exact hx (hsub ((q.takeUntil z hm).fst_mem_support_of_mem_edges he))
end Cyc
section Graph
variable {n Δ δ : ℕ} (G : Instance n Δ δ)
theorem adjW (w : Fin G.nW) (k : Fin Δ) : G.graph.Adj (Sum.inl w) (Sum.inr (G.edge (w, k)).1) := by
  rw [Instance.graph, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨k, rfl⟩⟩
theorem adjB (b : Fin G.nB) (j : Fin δ) :
    G.graph.Adj (Sum.inr b) (Sum.inl (G.edge.symm (b, j)).1) := by
  rw [Instance.graph, SimpleGraph.fromRel_adj]
  refine ⟨Sum.inr_ne_inl, Or.inr ⟨(G.edge.symm (b, j)).2, ?_⟩⟩
  simp
theorem simpleB (b : Fin G.nB) (j j' : Fin δ) (h : (G.edge.symm (b, j)).1 = (G.edge.symm (b, j')).1) :
    j = j' := G.swap.simple b j j' h
theorem parentW (b : Fin G.nB) (j : Fin δ) :
    (G.edge ((G.edge.symm (b, j)).1, (G.edge.symm (b, j)).2)).1 = b := by simp
theorem parentB (w : Fin G.nW) (k : Fin Δ) :
    (G.edge.symm ((G.edge (w, k)).1, (G.edge (w, k)).2)).1 = w := by simp
variable {g : ℕ} (hcyc : ∀ (a : Fin G.nW ⊕ Fin G.nB) (c : G.graph.Walk a a), c.IsCycle → g ≤ c.length)
include hcyc
theorem anchored : ∀ L : ℕ, L < g →
    (∀ w k v, v ∈ SubW G L w k → ∃ q : G.graph.Walk (Sum.inl w) v, q.IsPath ∧ q.length < L ∧
      Sum.inr (G.edge (w, k)).1 ∉ q.support) ∧
    (∀ b j v, v ∈ SubB G L b j → ∃ q : G.graph.Walk (Sum.inr b) v, q.IsPath ∧ q.length < L ∧
      Sum.inl (G.edge.symm (b, j)).1 ∉ q.support)
  | 0, _ => ⟨fun _ _ v hv => by rw [SubW] at hv; exact absurd hv (Set.notMem_empty v),
      fun _ _ v hv => by rw [SubB] at hv; exact absurd hv (Set.notMem_empty v)⟩
  | L + 1, hL => by
    obtain ⟨ihW, ihB⟩ := anchored L (by omega)
    constructor
    · intro w k v hv
      rw [SubW_succ] at hv
      rcases hv with hv | hv
      · subst hv
        exact ⟨Walk.nil, Walk.IsPath.nil, by simp, by simp⟩
      · obtain ⟨nn, hnn⟩ := Set.mem_iUnion.1 hv
        obtain ⟨q, hq, hql, hqa⟩ := ihB _ _ v hnn
        rw [parentB] at hqa
        refine ⟨Walk.cons (adjW G w nn.1) q, (Walk.cons_isPath_iff _ _).2 ⟨hq, hqa⟩,
          by simp only [Walk.length_cons]; omega, ?_⟩
        simp only [Walk.support_cons, List.mem_cons, Sum.inr_ne_inl, false_or]
        refine avoid_helper hcyc (adjW G w nn.1) (adjW G w k) ?_ q hqa hql hL
        intro h
        exact nn.2 (G.simple w _ _ (Sum.inr_injective h))
    · intro b j v hv
      rw [SubB_succ] at hv
      rcases hv with hv | hv
      · subst hv
        exact ⟨Walk.nil, Walk.IsPath.nil, by simp, by simp⟩
      · obtain ⟨nn, hnn⟩ := Set.mem_iUnion.1 hv
        obtain ⟨q, hq, hql, hqa⟩ := ihW _ _ v hnn
        rw [parentW] at hqa
        refine ⟨Walk.cons (adjB G b nn.1) q, (Walk.cons_isPath_iff _ _).2 ⟨hq, hqa⟩,
          by simp only [Walk.length_cons]; omega, ?_⟩
        simp only [Walk.support_cons, List.mem_cons, Sum.inl_ne_inr, false_or]
        refine avoid_helper hcyc (adjB G b nn.1) (adjB G b j) ?_ q hqa hql hL
        intro h
        exact nn.2 (simpleB G b _ _ (Sum.inl_injective h))
theorem good : ∀ L : ℕ, 2 * L < g + 2 → (∀ w k, GoodW G L w k) ∧ (∀ b j, GoodB G L b j)
  | 0, _ => ⟨fun _ _ => by rw [GoodW]; trivial, fun _ _ => by rw [GoodB]; trivial⟩
  | L + 1, hL => by
    obtain ⟨ihW, ihB⟩ := good L (by omega)
    obtain ⟨aW, aB⟩ := anchored G hcyc L (by omega)
    constructor
    · intro w k
      rw [GoodW_succ]
      refine ⟨fun nn => ihB _ _, fun nn nn' hne => ?_, ?_⟩
      · dsimp only
        rw [Set.disjoint_left]
        intro v h1 h2
        obtain ⟨q, hq, hql, hqa⟩ := aB _ _ v h1
        obtain ⟨q', hq', hql', hqa'⟩ := aB _ _ v h2
        rw [parentB] at hqa hqa'
        refine disj_helper hcyc (adjW G w nn.1) (adjW G w nn'.1) ?_ q q' hq hq' hqa hqa' (by omega)
        intro h
        exact hne (Subtype.ext (G.simple w _ _ (Sum.inr_injective h)))
      · intro hm
        obtain ⟨nn, hnn⟩ := Set.mem_iUnion.1 hm
        obtain ⟨q, _, _, hqa⟩ := aB _ _ _ hnn
        rw [parentB] at hqa
        exact hqa q.end_mem_support
    · intro b j
      rw [GoodB_succ]
      refine ⟨fun nn => ihW _ _, fun nn nn' hne => ?_, ?_⟩
      · dsimp only
        rw [Set.disjoint_left]
        intro v h1 h2
        obtain ⟨q, hq, hql, hqa⟩ := aW _ _ v h1
        obtain ⟨q', hq', hql', hqa'⟩ := aW _ _ v h2
        rw [parentW] at hqa hqa'
        refine disj_helper hcyc (adjB G b nn.1) (adjB G b nn'.1) ?_ q q' hq hq' hqa hqa' (by omega)
        intro h
        exact hne (Subtype.ext (simpleB G b _ _ (Sum.inl_injective h)))
      · intro hm
        obtain ⟨nn, hnn⟩ := Set.mem_iUnion.1 hm
        obtain ⟨q, _, _, hqa⟩ := aW _ _ _ hnn
        rw [parentW] at hqa
        exact hqa q.end_mem_support
theorem root_good (b : Fin G.nB) (L : ℕ) (hL : 2 * L < g) :
    (∀ m : Fin δ, GoodW G L (G.edge.symm (b, m)).1 (G.edge.symm (b, m)).2) ∧
    (Pairwise fun m m' : Fin δ => Disjoint (SubW G L (G.edge.symm (b, m)).1 (G.edge.symm (b, m)).2)
      (SubW G L (G.edge.symm (b, m')).1 (G.edge.symm (b, m')).2)) ∧
    Sum.inr b ∉ ⋃ m : Fin δ, SubW G L (G.edge.symm (b, m)).1 (G.edge.symm (b, m)).2 := by
  obtain ⟨aW, _⟩ := anchored G hcyc L (by omega)
  refine ⟨fun m => (good G hcyc L (by omega)).1 _ _, fun m m' hne => ?_, ?_⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro v h1 h2
    obtain ⟨q, hq, hql, hqa⟩ := aW _ _ v h1
    obtain ⟨q', hq', hql', hqa'⟩ := aW _ _ v h2
    rw [parentW] at hqa hqa'
    refine disj_helper hcyc (adjB G b m) (adjB G b m') ?_ q q' hq hq' hqa hqa' (by omega)
    intro h
    exact hne (simpleB G b _ _ (Sum.inl_injective h))
  · intro hm
    obtain ⟨m, hnn⟩ := Set.mem_iUnion.1 hm
    obtain ⟨q, _, _, hqa⟩ := aW _ _ _ hnn
    rw [parentW] at hqa
    exact hqa q.end_mem_support
end Graph
end AutomaticSelfReduction.Lifting.LVL
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.LVL
open AutomaticSelfReduction.Lifting
theorem comm4_mp {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun x : (A × B) × (C × D) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have a1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have a2 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm
  have a3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have a4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have a5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  have := a5.comp (a4.comp (a3.comp (a2.comp a1)))
  exact this
section Main
variable {n Δ δ : ℕ} (G : Instance n Δ δ)
abbrev JJ : Type := (Fin G.nW → JW Δ δ) × (Fin G.nB → JB Δ δ)
def toXi {S : Type} (z : Rand S G × JJ G) : Xi G :=
  (MeasurableEquiv.sumPiEquivProdPi (XV G)).symm
    ((fun w => ((z.1.2.1 w, z.2.1 w) : Private Δ × JW Δ δ)),
      (fun b => ((z.1.2.2 b, z.2.2 b) : Private δ × JB Δ δ)))
variable [Fact (0 < Δ)] [Fact (0 < δ)]
noncomputable def nuJ : Measure (JJ G) :=
  (Measure.pi fun _ : Fin G.nW => Measure.infinitePi fun L => ctreeMeasure δ Δ L).prod
    (Measure.pi fun _ : Fin G.nB => Measure.infinitePi fun L => ctreeMeasure Δ δ L)
instance : IsProbabilityMeasure (nuJ G) := by unfold nuJ; infer_instance
theorem toXi_mp {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : Rand S G × JJ G => (z.1.1, toXi G z))
      ((randMeasure μ G).prod (nuJ G)) (μ.prod (Measure.pi (PV G))) := by
  have t1 := measurePreserving_prodAssoc μ
    ((Measure.pi fun _ : Fin G.nW => privateMeasure Δ).prod
      (Measure.pi fun _ : Fin G.nB => privateMeasure δ)) (nuJ G)
  have t2 := (MeasurePreserving.id μ).prod (comm4_mp
    (Measure.pi fun _ : Fin G.nW => privateMeasure Δ)
    (Measure.pi fun _ : Fin G.nB => privateMeasure δ)
    (Measure.pi fun _ : Fin G.nW => Measure.infinitePi fun L => ctreeMeasure δ Δ L)
    (Measure.pi fun _ : Fin G.nB => Measure.infinitePi fun L => ctreeMeasure Δ δ L))
  have t3 := (MeasurePreserving.id μ).prod
    ((measurePreserving_arrowProdEquivProdArrow (Private Δ) (JW Δ δ) (Fin G.nW)
      (fun _ => privateMeasure Δ) (fun _ => Measure.infinitePi fun L => ctreeMeasure δ Δ L)).symm.prod
     (measurePreserving_arrowProdEquivProdArrow (Private δ) (JB Δ δ) (Fin G.nB)
      (fun _ => privateMeasure δ) (fun _ => Measure.infinitePi fun L => ctreeMeasure Δ δ L)).symm)
  have t4 := (MeasurePreserving.id μ).prod (measurePreserving_sumPiEquivProdPi_symm (PV G))
  have := t4.comp (t3.comp (t2.comp t1))
  exact this
noncomputable def Proot (b : Fin G.nB) (t : ℕ) (ξ : Xi G) : Tape × (Fin δ → CTree Δ δ (t + 2)) :=
  ((xB G ξ b).1.2, fun j => PsiW G ξ (t + 2) (G.edge.symm (b, (xB G ξ b).1.1.perm j)).1
    (G.edge.symm (b, (xB G ξ b).1.1.perm j)).2)
theorem Proot_mp {g : ℕ}
    (hcyc : ∀ (a : Fin G.nW ⊕ Fin G.nB) (c : G.graph.Walk a a), c.IsCycle → g ≤ c.length)
    (b : Fin G.nB) (t : ℕ) (hg : 2 * (t + 2) < g) :
    MeasurePreserving (Proot G b t) (Measure.pi (PV G)) (rootMeasure δ Δ t) := by
  obtain ⟨h1, h2, h3⟩ := root_good G hcyc b (t + 2) hg
  have hC := claim G (t + 2)
  let Y : Xi G → (Fin δ → CTree Δ δ (t + 2)) :=
    fun ξ m => PsiW G ξ (t + 2) (G.edge.symm (b, m)).1 (G.edge.symm (b, m)).2
  have hYm : Measurable Y := measurable_pi_lambda _ fun m => (hC.1 _ _ (h1 m)).1
  have hYd : DependsOn Y (⋃ m : Fin δ, SubW G (t + 2) (G.edge.symm (b, m)).1
      (G.edge.symm (b, m)).2) := fun ξ ξ' h =>
    funext fun m => (hC.1 _ _ (h1 m)).2.1 (fun v hv => h v (Set.mem_iUnion.2 ⟨m, hv⟩))
  have hYl : (Measure.pi (PV G)).map Y = Measure.pi fun _ => ctreeMeasure Δ δ (t + 2) := by
    rw [family_law (PV G) _ h2
      (fun m ξ => PsiW G ξ (t + 2) (G.edge.symm (b, m)).1 (G.edge.symm (b, m)).2)
      (fun m => (hC.1 _ _ (h1 m)).1) (fun m => (hC.1 _ _ (h1 m)).2.1)]
    congr 1; funext m; exact (hC.1 _ _ (h1 m)).2.2
  have hxm : Measurable (fun ξ : Xi G => (xB G ξ b).1) :=
    measurable_fst.comp (measurable_pi_apply (Sum.inr b))
  have hxd : DependsOn (fun ξ : Xi G => (xB G ξ b).1) {Sum.inr b} := fun ξ ξ' h => by
    simp only [xB]; rw [h _ rfl]
  have hxl : (Measure.pi (PV G)).map (fun ξ : Xi G => (xB G ξ b).1) = privateMeasure δ := by
    have mp1 : MeasurePreserving (fun ξ : Xi G => ξ (Sum.inr b)) (Measure.pi (PV G)) (PV G (Sum.inr b)) :=
      measurePreserving_eval (PV G) (Sum.inr b)
    have mp2 : MeasurePreserving (Prod.fst : Private δ × JB Δ δ → Private δ)
        ((privateMeasure δ).prod (Measure.infinitePi fun L => ctreeMeasure Δ δ L)) (privateMeasure δ) :=
      measurePreserving_fst
    exact (mp2.comp mp1).map_eq
  have hZl : (Measure.pi (PV G)).map (fun ξ => ((xB G ξ b).1, Y ξ)) =
      (privateMeasure δ).prod (Measure.pi fun _ => ctreeMeasure Δ δ (t + 2)) := by
    rw [pair_law (PV G) {Sum.inr b} _ (Set.disjoint_singleton_left.2 h3) _ _ hxm hYm hxd hYd, hYl,
      hxl]
  have hR := root_measurable (a := δ) (C := CTree Δ δ (t + 2))
  have heq : Proot G b t = (fun x : Private δ × (Fin δ → CTree Δ δ (t + 2)) =>
      (x.1.2, fun j => x.2 (x.1.1.perm j))) ∘ (fun ξ => ((xB G ξ b).1, Y ξ)) := rfl
  rw [heq]
  refine ⟨hR.comp (hxm.prodMk hYm), ?_⟩
  rw [← Measure.map_map hR (hxm.prodMk hYm), hZl, root_map]
  rfl
end Main
end AutomaticSelfReduction.Lifting.LVL
open MeasureTheory
namespace AutomaticSelfReduction.Lifting.LVL
open AutomaticSelfReduction.Lifting
theorem states_deg0 {S : Type} {n Δ : ℕ} (G : Instance n Δ 0) (ω : Rand S G) (b : Fin G.nB) :
    ∀ (t : ℕ) (ch : Fin 0 → CTree Δ 0 (t + 1)), (states G ω (t + 1)).2 b = rsp t (ω.2.2 b).2 ch
  | 0, ch => by
    rw [states_succ_B, rsp_zero']
    exact mkS_eq rfl fun j => j.elim0
  | t + 1, ch => by
    rw [states_succ_B, rsp_succ']
    exact mkS_eq (states_deg0 G ω b t _) fun j => j.elim0
theorem main {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {n Δ δ : ℕ} (G : Instance n Δ δ) (t : ℕ) (hg : G.GirthAtLeast (2 * t + 5)) (b : Fin G.nB) :
    ∃ (J : Type) (_ : MeasurableSpace J) (ν : Measure J) (_ : IsProbabilityMeasure ν)
      (Ψ : Rand S G × J → Tape × (Fin δ → CTree Δ δ (t + 2))),
      Measurable Ψ ∧
      MeasurePreserving (fun z : Rand S G × J => (z.1.1, Ψ z)) ((randMeasure μ G).prod ν)
        (μ.prod (rootMeasure δ Δ t)) ∧
      ∀ z : Rand S G × J, (states G z.1 t).2 b = rstate t (Ψ z).1 (Ψ z).2 ∧
        ∀ j : Fin δ,
          (states G z.1 (t + 1)).1 (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1 =
              dsp t (rstate t (Ψ z).1 (Ψ z).2) j ((Ψ z).2 j) ∧
          (z.1.2.1 (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1).1.perm.symm
              (G.edge.symm (b, (z.1.2.2 b).1.perm j)).2 =
            ((Ψ z).2 j : (Tape × Fin Δ) × (Fin Δ → CTree δ Δ (t + 1))).1.2 := by
  have hcyc : ∀ (a : Fin G.nW ⊕ Fin G.nB) (c : G.graph.Walk a a), c.IsCycle →
      2 * t + 5 ≤ c.length := fun a c hc => by
    have := hg a c hc
    exact_mod_cast this
  by_cases hδ : δ = 0
  · subst hδ
    let e0 : Fin 0 → CTree Δ 0 (t + 2) := fun j => j.elim0
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
      fun z => ((z.1.2.2 b).2, e0), ?_, ?_, ?_⟩
    · exact (measurable_snd.comp ((measurable_pi_apply b).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk measurable_const
    · have m1 : MeasurePreserving (fun x : (Fin G.nW → Private Δ) × (Fin G.nB → Private 0) => x.2 b)
          ((Measure.pi fun _ : Fin G.nW => privateMeasure Δ).prod
            (Measure.pi fun _ : Fin G.nB => privateMeasure 0)) (privateMeasure 0) :=
        (measurePreserving_eval (fun _ : Fin G.nB => privateMeasure 0) b).comp measurePreserving_snd
      have m2 : MeasurePreserving (Prod.snd : Private 0 → Tape) (privateMeasure 0) tapeMeasure :=
        measurePreserving_snd
      have m3 : MeasurePreserving (fun x : Tape => (x, e0)) tapeMeasure (rootMeasure 0 Δ t) := by
        refine ⟨measurable_id.prodMk measurable_const, ?_⟩
        unfold rootMeasure
        rw [Measure.pi_of_empty _ e0, Measure.prod_dirac]
      have m4 := (MeasurePreserving.id μ).prod (m3.comp (m2.comp m1))
      have m5 := m4.comp (measurePreserving_fst (μ := randMeasure μ G) (ν := Measure.dirac ()))
      exact m5
    · intro z
      refine ⟨?_, fun j => j.elim0⟩
      cases t with
      | zero => rfl
      | succ t => exact states_deg0 G z.1 b t _
  · have hδp : 0 < δ := Nat.pos_of_ne_zero hδ
    have hΔp : 0 < Δ := (G.edge.symm (b, ⟨0, hδp⟩)).2.pos
    haveI : Fact (0 < Δ) := ⟨hΔp⟩
    haveI : Fact (0 < δ) := ⟨hδp⟩
    have hP := Proot_mp G hcyc b t (by omega)
    refine ⟨JJ G, inferInstance, nuJ G, inferInstance, fun z => Proot G b t (toXi G z), ?_, ?_, ?_⟩
    · exact hP.measurable.comp ((toXi_mp G μ).measurable.snd)
    · have := ((MeasurePreserving.id μ).prod hP).comp (toXi_mp G μ)
      exact this
    · intro z
      have hW : ∀ w, (xW G (toXi G z) w).1 = z.1.2.1 w := fun w => rfl
      have hB : ∀ b, (xB G (toXi G z) b).1 = z.1.2.2 b := fun b => rfl
      have hroot := root_state G z.1 (toXi G z) hW hB b t
      refine ⟨hroot, fun j => ⟨?_, ?_⟩⟩
      · have h2 := (corr G z.1 (toXi G z) hW hB t).1 (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1
          (G.edge.symm (b, (z.1.2.2 b).1.perm j)).2
        simp only [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h2
        rw [h2, hroot]
        rfl
      · have h3 := croot_PsiW G (toXi G z) (t + 1) (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1
          (G.edge.symm (b, (z.1.2.2 b).1.perm j)).2
        exact (congrArg Prod.snd h3).symm
end AutomaticSelfReduction.Lifting.LVL
open AutomaticSelfReduction.Lifting
theorem solution {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {n Δ δ : ℕ} (G : Instance n Δ δ) (t : ℕ) (hg : G.GirthAtLeast (2 * t + 5)) (b : Fin G.nB) :
    ∃ (J : Type) (_ : MeasurableSpace J) (ν : Measure J) (_ : IsProbabilityMeasure ν)
      (Ψ : Rand S G × J → Tape × (Fin δ → CTree Δ δ (t + 2))),
      Measurable Ψ ∧
      MeasurePreserving (fun z : Rand S G × J => (z.1.1, Ψ z)) ((randMeasure μ G).prod ν)
        (μ.prod (rootMeasure δ Δ t)) ∧
      ∀ z : Rand S G × J, (states G z.1 t).2 b = rstate t (Ψ z).1 (Ψ z).2 ∧
        ∀ j : Fin δ,
          (states G z.1 (t + 1)).1 (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1 =
              dsp t (rstate t (Ψ z).1 (Ψ z).2) j ((Ψ z).2 j) ∧
          (z.1.2.1 (G.edge.symm (b, (z.1.2.2 b).1.perm j)).1).1.perm.symm
              (G.edge.symm (b, (z.1.2.2 b).1.perm j)).2 =
            ((Ψ z).2 j : (Tape × Fin Δ) × (Fin Δ → CTree δ Δ (t + 1))).1.2 :=
  AutomaticSelfReduction.Lifting.LVL.main μ G t hg b
