-- Prove2me | solution 1 for DecompCommonAgency.proposition_10_v2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:16.616795+00:00
-- url     : https://prove2.me/submissions/209d4247-d6d0-4fab-8c60-1402a75806cd

import Mathlib
import Definitions.hex_91.hex_8b.Def_DecompCommonAgency_GeneralModel_v2

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private theorem splitFibres {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X → Y) (hp : Measurable p) (S : Set X) (hm : MeasurableSet S) (ha : S ∈ ae μ)
    (ρ : Y → Measure X) (hρ : ∀ y, IsProbabilityMeasure (ρ y))
    (hr : ∀ y ∈ p '' S, let L := S ∩ {z | p z = y}
      0 < μ L ∧ ∀ E, MeasurableSet E → E.Nonempty → E ⊆ L → ρ y E = μ E / μ L) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, y ∈ p '' S) ∧
      (∀ (u : Y → ℝ) (B : ℝ), (∀ y, |u y| ≤ B) → Integrable u ν) ∧
      ∀ f : X → ℝ, Integrable f μ → (∫ y, ∫ z, f z ∂ρ y ∂ν) = ∫ z, f z ∂μ := by
  classical
  let A := p '' S
  have hc : A.Countable := by
    apply (Measure.countable_meas_level_set_pos (μ := μ) hp).mono
    intro y hy
    exact (hr y hy).1.trans_le (measure_mono inter_subset_right)
  letI : Countable A := hc.to_subtype
  let F (y : A) := S ∩ {z | p z = y.val}
  let w (y : A) := μ (F y)
  have hw (y : A) : 0 < w y := (hr y.val y.property).1
  have ht (y : A) : w y ≠ ⊤ := measure_ne_top μ _
  have hF (y : A) : MeasurableSet (F y) := hm.inter (hp (measurableSet_singleton _))
  have hd : Pairwise (fun y z => Disjoint (F y) (F z)) := by
    intro y z hne
    exact disjoint_left.mpr fun _ hy hz => hne (Subtype.ext (hy.2.symm.trans hz.2))
  have hu : (⋃ y, F y) = S := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    exact mem_iUnion.mpr ⟨⟨p z, z, hz, rfl⟩, hz, rfl⟩
  have total : ∑' y, w y = 1 := by
    unfold w
    rw [← measure_iUnion hd hF, hu]
    exact (mem_ae_iff_prob_eq_one hm).mp ha
  let ν := Measure.sum (fun y : A => w y • Measure.dirac y.val)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.sum_apply, total]
  refine ⟨ν, hprob, ?_, ?_, ?_⟩
  · apply Measure.ae_sum_iff.mpr
    intro y
    apply Measure.ae_smul_measure
    simp only [ae_dirac_eq, eventually_pure]
    exact y.property
  · intro u B hB
    refine Integrable.of_bound ?_ B (Eventually.of_forall fun y => by simpa using hB y)
    exact aestronglyMeasurable_sum_measure_iff.mpr fun y =>
      aestronglyMeasurable_dirac.smul_measure _
  · intro f hf
    have hres (y : A) : μ.restrict (F y) = w y • ρ y.val := by
      letI := hρ y.val
      have hfull : ρ y.val (F y) = 1 := by
        rw [(hr y.val y.property).2 _ (hF y) (nonempty_of_measure_ne_zero (hw y).ne')
          (Subset.refl _)]
        exact ENNReal.div_self (hw y).ne' (ht y)
      have hy : ∀ᵐ z ∂ρ y.val, z ∈ F y := (mem_ae_iff_prob_eq_one (hF y)).mpr hfull
      ext E hE
      rw [Measure.restrict_apply hE, Measure.smul_apply, smul_eq_mul,
        ← Measure.measure_inter_eq_of_ae (s := E) hy, inter_comm (F y) E]
      rcases (E ∩ F y).eq_empty_or_nonempty with he | he
      · rw [he, measure_empty, measure_empty, mul_zero]
      · rw [(hr y.val y.property).2 _ (hE.inter (hF y)) he inter_subset_right]
        exact (ENNReal.mul_div_cancel (hw y).ne' (ht y)).symm
    have hi := integral_iUnion hF hd (hf.integrableOn (s := ⋃ y, F y))
    rw [hu, Measure.restrict_eq_self_of_ae_mem ha] at hi
    unfold ν
    rw [integral_sum_dirac ht, hi]
    apply tsum_congr
    intro y
    rw [hres y, integral_smul_measure]

theorem solution {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [∀ i, T1Space (O i)] [∀ i, SecondCountableTopology (O i)] [∀ i, OpensMeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (i : ι) → T → O i)
    (hoptimal : GeneralAgentOptimal G σ) :
    ((IsPureAgentStrategy σ → IIA1 σ → (∀ i, P3Optimal G σ φstar i (φstar i)) →
      IsGeneralPBE_v2 G (rangeProfile G.type_nonempty φstar) σ) ∧
     (IIA2 σ → (∀ i, P3PrimeOptimal G σ φstar i) → MEN G σ φstar →
      (∃ B : ℝ, ∀ o t, |G.agentUtility o t| ≤ B) →
      (∀ i, GeneralPayoffIntegrable G σ (rangeProfile G.type_nonempty φstar) i) →
      IsGeneralPBE_v2 G (rangeProfile G.type_nonempty φstar) σ)) := by
  classical
  let R := rangeProfile G.type_nonempty φstar
  let N (i : ι) (x : O i) := replaceMenu R i ⟨{x}, singleton_nonempty _⟩
  have inDev (i : ι) (A : Menu (O i)) (o : OutcomeProfile ι O) :
      InMenuProfile (replaceMenu R i A) o ↔ o i ∈ A ∧ ∀ j, j ≠ i → o j ∈ R j := by
    constructor
    · intro h
      exact ⟨by simpa [replaceMenu] using h i, fun j hj => by simpa [replaceMenu, hj] using h j⟩
    · rintro ⟨h, hr⟩ j
      by_cases he : j = i
      · subst j; simpa [replaceMenu] using h
      · simpa [replaceMenu, he] using hr j he
  have sub (i : ι) (A B : Menu (O i)) (h : A.carrier ⊆ B.carrier) :
      MenuProfileLE (replaceMenu R i A) (replaceMenu R i B) := by
    intro j
    by_cases he : j = i
    · subst j; simpa [replaceMenu] using h
    · simp [replaceMenu, he]
  have prob (M : MenuProfile ι O) (t : T) : IsProbabilityMeasure (σ M t) :=
    ⟨(hoptimal M t).1⟩
  have vals (i : ι) (x : O i) (t : T) : ∃ v, IsGeneralIndirectValue G R i x t v := by
    obtain ⟨p, hp⟩ := (hoptimal (N i x) t).2.1
    obtain ⟨hm, ho⟩ := (hoptimal (N i x) t).2.2 p hp
    refine ⟨G.agentUtility p t, p, (inDev i _ p).mp hm, rfl, ?_⟩
    exact fun q hq => ho q ((inDev i _ q).mpr hq)
  choose v hv using vals
  have best (i : ι) (A : Menu (O i)) (t : T) (a : OutcomeProfile ι O)
      (ha : a ∈ (σ (replaceMenu R i A) t).support) (x : O i) (hx : x ∈ A) :
      v i x t ≤ v i (a i) t := by
    obtain ⟨hm, ho⟩ := (hoptimal _ t).2.2 a ha
    obtain ⟨p, hp, he, _⟩ := hv i x t
    obtain ⟨_, _, _, hub⟩ := hv i (a i) t
    rw [← he]
    exact (ho p ((inDev i A p).mpr ⟨hp.1.symm ▸ hx, hp.2⟩)).trans
      (hub a ⟨rfl, ((inDev i A a).mp hm).2⟩)
  constructor
  · intro pureS hiia opt
    refine ⟨hoptimal, ?_⟩
    intro i
    have hopt := opt i
    change GeneralIC G R i (φstar i) ∧ GeneralPayoffIntegrable G σ (replaceMenu R i (R i)) i ∧
      ∀ ψ : T → O i, GeneralIC G R i ψ →
        GeneralPayoffIntegrable G σ (replaceMenu R i (rangeMenu G.type_nonempty ψ)) i →
        generalValue G σ (replaceMenu R i (rangeMenu G.type_nonempty ψ)) i ≤
          generalValue G σ (replaceMenu R i (R i)) i at hopt
    have he : replaceMenu R i (R i) = R := Function.update_eq_self _ _
    rw [he] at hopt
    refine ⟨hopt.2.1, ?_⟩
    intro A hi
    let M := replaceMenu R i A
    choose a ha using pureS M
    have hsingle (t : T) : (σ M t).support ⊆ {a t} :=
      Measure.support_subset_of_isClosed isClosed_singleton (by rw [ha t]; simp [ae_dirac_eq])
    have hs (t : T) : a t ∈ (σ M t).support := by
      obtain ⟨p, hp⟩ := (hoptimal M t).2.1
      have heq : p = a t := hsingle t hp
      exact heq ▸ hp
    let ψ (t : T) := a t i
    let B := rangeMenu G.type_nonempty ψ
    have hm (t : T) := (inDev i A _).mp ((hoptimal M t).2.2 _ (hs t)).1
    have hf : GeneralIC G R i ψ := fun t s =>
      ⟨_, _, hv i (ψ t) t, hv i (ψ s) t, best i A t (a t) (hs t) _ (hm s).1⟩
    have hsub : B.carrier ⊆ A.carrier := by
      rintro _ ⟨s, rfl⟩
      exact (hm s).1
    have hσ : σ (replaceMenu R i B) = σ M := by
      funext t
      apply hiia t M _ (sub i B A hsub)
      intro p hp
      have heq : p = a t := hsingle t hp
      subst p
      exact (inDev i B _).mpr ⟨⟨t, rfl⟩, (hm t).2⟩
    have hpay : (fun t => generalPayoffAt G σ (replaceMenu R i B) i t) =
        fun t => generalPayoffAt G σ M i t := by simp only [generalPayoffAt, hσ]
    have hInt : GeneralPayoffIntegrable G σ (replaceMenu R i B) i := by
      constructor
      · rw [hσ]; exact hi.1
      · rw [hpay]; exact hi.2
    have hval : generalValue G σ (replaceMenu R i B) i ≤ generalValue G σ R i :=
      hopt.2.2 ψ hf hInt
    unfold generalValue at hval
    rw [hpay] at hval
    exact hval
  · rintro hiia hprog hmen ⟨B, hB⟩ hInt
    refine ⟨hoptimal, fun i => ⟨hInt i, ?_⟩⟩
    intro A hi
    let M := replaceMenu R i A
    let p (o : OutcomeProfile ι O) := o i
    let ρ (t : T) (x : O i) := σ (N i x) t
    have hν (t : T) : ∃ ν : Measure (O i), IsProbabilityMeasure ν ∧
        (∀ᵐ x ∂ν, x ∈ p '' (σ M t).support) ∧
        (∀ s, Integrable (fun x => v i x s) ν) ∧
        (∫ x, generalPayoffAt G σ (N i x) i t ∂ν) = generalPayoffAt G σ M i t := by
      letI := prob M t
      let S := (σ M t).support
      have hsplit : ∀ x ∈ p '' S, let L := S ∩ {z | p z = x}
          0 < σ M t L ∧ ∀ E, MeasurableSet E → E.Nonempty → E ⊆ L →
            ρ t x E = σ M t E / σ M t L := by
        rintro x ⟨a, ha, rfl⟩
        have haM := (inDev i A _).mp ((hoptimal M t).2.2 a ha).1
        have hsub : MenuProfileLE (N i (p a)) M :=
          sub i _ A (singleton_subset_iff.mpr haM.1)
        have hsurv : (σ M t).support ∩ {o | InMenuProfile (N i (p a)) o} =
            S ∩ {o | p o = p a} := by
          ext o
          refine ⟨fun h => ⟨h.1, ((inDev i _ o).mp h.2).1⟩, ?_⟩
          rintro ⟨ho, he⟩
          exact ⟨ho, (inDev i _ _).mpr ⟨he,
            ((inDev i A _).mp ((hoptimal M t).2.2 o ho).1).2⟩⟩
        have h := hiia t M (N i (p a)) hsub
        dsimp only at h
        rw [hsurv] at h
        exact ⟨h.1 ⟨a, ha, rfl⟩, h.2⟩
      obtain ⟨ν, hp, hs, hbg, hvv⟩ := splitFibres (σ M t) p (measurable_pi_apply i) S
        (Measure.isClosed_support.measurableSet) Measure.support_mem_ae (ρ t)
        (fun x => prob (N i x) t) hsplit
      refine ⟨ν, hp, hs, ?_, hvv (fun o => G.principalUtility i o t) (hi.1 t)⟩
      intro s
      apply hbg _ B
      intro x
      obtain ⟨o, _, he, _⟩ := hv i x s
      exact he ▸ hB o s
    choose ψ hprob hs hint he using hν
    have hψ : IsStochasticMechanism ψ := hprob
    have hIC : GeneralMixedIC G R i ψ := by
      intro t s
      refine ⟨_, _, ⟨fun x => v i x t, fun x => hv i x t, hint t t, rfl⟩,
        ⟨fun x => v i x t, fun x => hv i x t, hint s t, rfl⟩, ?_⟩
      obtain ⟨a, ha⟩ := (hoptimal M t).2.1
      have hmem (s : T) (o : OutcomeProfile ι O) (ho : o ∈ (σ M s).support) : o i ∈ A :=
        ((inDev i A _).mp ((hoptimal M s).2.2 o ho).1).1
      letI := hprob t
      letI := hprob s
      calc
        _ ≤ ∫ _x, v i (a i) t ∂ψ s := by
          apply integral_mono_ae (hint s t) (integrable_const _)
          filter_upwards [hs s] with x hx
          obtain ⟨o, ho, rfl⟩ := hx
          exact best i A t a ha _ (hmem s o ho)
        _ = ∫ _x, v i (a i) t ∂ψ t := by simp
        _ ≤ _ := by
          apply integral_mono_ae (integrable_const _) (hint t t)
          filter_upwards [hs t] with x hx
          obtain ⟨o, ho, rfl⟩ := hx
          exact best i A t o ho _ (hmem t a ha)
    have hfun : (fun t => ∫ x, generalPayoffAt G σ (N i x) i t ∂ψ t) =
        (fun t => generalPayoffAt G σ M i t) := funext he
    have hInt' : Integrable (fun t => ∫ x, generalPayoffAt G σ (N i x) i t ∂ψ t) G.prior := by
      rw [hfun]
      exact hi.2
    have hval := (hprog i).2.2.2 ψ hψ hIC hInt'
    change (∫ t, ∫ x, generalPayoffAt G σ (N i x) i t ∂ψ t ∂G.prior) ≤
      ∫ t, ∫ x, generalPayoffAt G σ (N i x) i t ∂Measure.dirac (φstar i t) ∂G.prior at hval
    rw [hfun] at hval
    simp only [integral_dirac] at hval
    exact hval.trans (hmen i)
