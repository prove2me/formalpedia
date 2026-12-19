-- Prove2me | solution 1 for DecompCommonAgency.proposition_11
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:01.064628+00:00
-- url     : https://prove2.me/submissions/f7e8ce1a-a3f4-44e4-90f4-ad27ad873e82

import Mathlib
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

private def cylinders (U : Type*) : MeasurableSpace (U → Bool) where
  MeasurableSet' s := ∃ D : Set U, D.Countable ∧
    ∀ f g : U → Bool, EqOn f g D → (f ∈ s ↔ g ∈ s)
  measurableSet_empty := ⟨∅, countable_empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro s ⟨D, hD, h⟩
    exact ⟨D, hD, fun f g he => not_congr (h f g he)⟩
  measurableSet_iUnion := by
    intro s hs
    choose D hd h using hs
    refine ⟨⋃ n, D n, countable_iUnion hd, ?_⟩
    intro f g he
    simp only [mem_iUnion]
    exact exists_congr fun n => h n f g (he.mono (subset_iUnion D n))

private theorem point_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (sep : ∀ p q : X, p ≠ q → ∃ S : Set X, IsOpen S ∧ MeasurableSet S ∧ p ∈ S ∧ q ∉ S)
    (x : X) : (Measure.dirac x).support = {x} := by
  ext y
  constructor
  · intro hy
    by_contra hne
    obtain ⟨S, ho, hm, hs, hn⟩ := sep y x hne
    have hp := (Measure.mem_support_iff_forall _).mp hy S (ho.mem_nhds hs)
    simp [Measure.dirac_apply' x hm, hn] at hp
  · rintro rfl
    refine (Measure.mem_support_iff_forall _).mpr ?_
    intro S hs
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hs)]
    exact zero_lt_one

private noncomputable def pureConditionals {ι : Type*} [DecidableEq ι]
    {T : Type*} {O : ι → Type*} [MeasurableSpace T] [∀ i, MeasurableSpace (O i)]
    (pick : MenuProfile ι O → OutcomeProfile ι O) :
    ConditionalSystem (T := T) (O := O) (fun M _ => Measure.dirac (pick M)) where
  cond M _ i x := Measure.dirac (Function.update (pick M) i x)
  probability _ _ _ _ := inferInstance
  fiber M _ i x := Measure.dirac_apply_of_mem (by simp)
  disintegrates := by
    classical
    intro M _ i E hE
    rw [Measure.map_dirac' (measurable_pi_apply i)]
    have hm : Measurable (fun x => ENNReal.ofReal
        ((Measure.dirac (Function.update (pick M) i x) E).toReal)) := by
      have h : Measurable (fun x => Measure.dirac (Function.update (pick M) i x) E) := by
        simp only [Measure.dirac_apply' _ hE]
        exact (measurable_const.indicator hE).comp (measurable_update _)
      exact h.ennreal_toReal.ennreal_ofReal
    rw [lintegral_dirac' _ hm, Function.update_eq_self, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem uniformCounterexample : ¬ (∀ {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O)
    (hpbe : IsGeneralPBE G M σ),
    ((IsPureAgentStrategy σ → IIA1 σ →
      ∃ φstar : (i : ι) → T → O i,
        (∀ i, (rangeMenu G.type_nonempty (φstar i)).carrier ⊆ (M i).carrier) ∧
        ∀ i, P4Optimal G σ M i (φstar i)) ∧
     (IIA2 σ → ∀ C : ConditionalSystem σ, MixedAlignment G σ M C →
      ∃ φstar : (i : ι) → T → O i,
        (∀ i, (rangeMenu G.type_nonempty (φstar i)).carrier ⊆ (M i).carrier) ∧
        ∀ i, P4Optimal G σ M i (φstar i)))) := by
  classical
  intro h
  let I := ULift.{uι} Bool
  let T := PUnit.{uT+1}
  let U := ULift.{uO} ℝ
  let A := U → Bool
  letI : MeasurableSpace A := cylinders U
  let O : I → Type uO := fun _ => A
  let i : I := ⟨false⟩
  let j : I := ⟨true⟩
  let t : T := PUnit.unit
  let u : U := ⟨0⟩
  let a : A := fun _ => false
  let b : A := fun r => decide (r.down = 1)
  let c : A := fun _ => true
  have hab : a ≠ b := by
    intro he
    have := congrFun he (⟨1⟩ : U)
    simp [a, b] at this
  have cell (r : U) (v : Bool) : MeasurableSet {x : A | x r = v} := by
    refine ⟨{r}, countable_singleton _, ?_⟩
    intro f g he
    change f r = v ↔ g r = v
    rw [he (mem_singleton r)]
  have sep (p q : A) (hpq : p ≠ q) :
      ∃ S : Set A, IsOpen S ∧ MeasurableSet S ∧ p ∈ S ∧ q ∉ S := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hpq
    exact ⟨{x | x r = p r}, (isOpen_discrete {p r}).preimage (continuous_apply r : Continuous (fun f : A => f r)),
      cell _ _, rfl, Ne.symm hr⟩
  have sep' (p q : OutcomeProfile I O) (hpq : p ≠ q) :
      ∃ S : Set (OutcomeProfile I O), IsOpen S ∧ MeasurableSet S ∧ p ∈ S ∧ q ∉ S := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hpq
    obtain ⟨S, ho, hm, hs, hn⟩ := sep _ _ hk
    exact ⟨(fun o => o k) ⁻¹' S, ho.preimage (continuous_apply k), measurable_pi_apply k hm, hs, hn⟩
  have notSingle (p : OutcomeProfile I O) : ¬ MeasurableSet {p} := by
    intro hm
    have hs : MeasurableSet ({p i} : Set A) := by
      have he : (Function.update p i) ⁻¹' {p} = {p i} := by
        ext x
        simp [Function.update_eq_self_iff]
      rw [← he]
      exact measurable_update _ hm
    obtain ⟨D, hD, hdep⟩ := hs
    have hex : ∃ r : U, r ∉ D := by
      by_contra! hsub
      apply not_countable_univ (α := ℝ)
      apply (hD.image ULift.down).mono
      intro r _
      exact ⟨⟨r⟩, hsub _, rfl⟩
    obtain ⟨r, hr⟩ := hex
    let f := Function.update (p i) r (!(p i r))
    have he : EqOn (p i) f D := by
      intro s hs
      exact (Function.update_of_ne (show s ≠ r from fun h => hr (h ▸ hs)) _ _).symm
    have hf : f = p i := (hdep _ _ he).mp rfl
    have := congrFun hf r
    simp [f] at this
  let M : MenuProfile I O := fun k => if k = i then ⟨{a,b}, ⟨a, by simp⟩⟩
    else ⟨{a,c}, ⟨a, by simp⟩⟩
  let d (N : MenuProfile I O) := if a ∈ N i ∧ b ∈ N i then c else a
  let pick (N : MenuProfile I O) : OutcomeProfile I O :=
    fun k => if d N ∈ N k then d N else Classical.choose (N k).nonempty
  have offered (N : MenuProfile I O) : InMenuProfile N (pick N) := by
    intro k
    unfold pick
    split
    · assumption
    · exact Classical.choose_spec _
  let σ : AgentStrategy I T O := fun N _ => Measure.dirac (pick N)
  let reward (o : OutcomeProfile I O) : ℝ := if o i u = true ∨ o j u = true then 1 else 0
  have meas : StronglyMeasurable reward := by
    apply Measurable.stronglyMeasurable
    have ev (k : I) : MeasurableSet {o : OutcomeProfile I O | o k u = true} :=
      (measurable_pi_apply k : Measurable (fun o : OutcomeProfile I O => o k)) (cell u true)
    exact Measurable.ite ((ev i).union (ev j)) measurable_const measurable_const
  let G : GeneralModel I T O := {
    prior := Measure.dirac t
    prior_probability := inferInstance
    type_nonempty := ⟨t⟩
    type_compact := isCompact_univ
    outcome_nonempty := fun _ => ⟨a⟩
    outcome_compact := fun _ => isCompact_univ
    agentUtility := fun _ _ => 0
    principalUtility := fun _ o _ => reward o }
  have hint (N : MenuProfile I O) (k : I) : GeneralPayoffIntegrable G σ N k := by
    refine ⟨fun _ => integrable_dirac' meas (by simp), ?_⟩
    change Integrable _ (Measure.dirac t)
    exact Integrable.of_finite
  have value (N : MenuProfile I O) (k : I) : generalValue G σ N k = reward (pick N) := by
    change (∫ _ : T, ∫ o, reward o ∂Measure.dirac (pick N) ∂Measure.dirac t) = _
    rw [integral_dirac' _ _ meas, integral_const]
    simp
  have hij : j ≠ i := by decide
  have hMi : (M i).carrier = {a,b} := by simp [M]
  have hMj : (M j).carrier = {a,c} := by simp [M, hij]
  have pj (N : MenuProfile I O) (he : N j = M j) : pick N j = d N := by
    have hm : d N ∈ N j := by
      rw [he]
      change d N ∈ (M j).carrier
      rw [hMj]
      unfold d
      split <;> simp
    exact if_pos hm
  have heq : reward (pick M) = 1 := by
    have ha : a ∈ M i := show a ∈ (M i).carrier by simp [hMi]
    have hb : b ∈ M i := show b ∈ (M i).carrier by simp [hMi]
    unfold reward
    rw [pj M rfl]
    simp [d, ha, hb, c]
  have hpbe : IsGeneralPBE G M σ := by
    constructor
    · intro N s
      have hs : (σ N s).support = {pick N} := point_support sep' _
      rw [hs]
      exact ⟨measure_univ, singleton_nonempty _, by rintro _ rfl; exact ⟨offered N, fun _ _ => le_rfl⟩⟩
    · intro k B
      refine ⟨hint _ _, hint _ _, ?_⟩
      rw [value, value, heq]
      unfold reward
      split <;> norm_num
  have hiia : IIA2 σ := by
    intro s N L _
    have hs : (σ N s).support = {pick N} := point_support sep' _
    constructor
    · rintro ⟨o, ho, hL⟩
      have he : o = pick N := by rw [hs] at ho; exact ho
      subst o
      have hm : pick N ∈ (σ N s).support ∩ {o | InMenuProfile L o} := ⟨ho, hL⟩
      rw [show σ N s = Measure.dirac (pick N) from rfl, Measure.dirac_apply_of_mem hm]
      exact zero_lt_one
    · intro E hm hn hsub
      have he : E = {pick N} := by
        refine Subset.antisymm ?_ ?_
        · exact fun o ho => hs ▸ (hsub ho).1
        · obtain ⟨o, ho⟩ := hn
          have he : o = pick N := by have hx := (hsub ho).1; rw [hs] at hx; exact hx
          exact singleton_subset_iff.mpr (he ▸ ho)
      exact (notSingle _ (he ▸ hm)).elim
  let C : ConditionalSystem σ := pureConditionals pick
  have halign : MixedAlignment G σ M C := by
    intro k
    have hs (s : T) : (Measure.map (fun o => o k) (σ M s)).support = {pick M k} := by
      unfold σ
      rw [Measure.map_dirac' (measurable_pi_apply k), point_support sep]
    refine ⟨fun _ => pick M k, fun _ _ _ => integrable_dirac' meas (by simp), ?_, ?_⟩
    · intro s
      rw [hs s]
      exact ⟨rfl, by rintro _ rfl; exact le_rfl⟩
    · intro s s' _ x hx
      rw [hs s'] at hx
      obtain rfl := hx
      exact le_rfl
  obtain ⟨φ, hφ, hopt⟩ := (h G M σ hpbe).2 hiia C halign
  let ψ : T → O i := fun _ => c
  have hψ : GeneralIC G M i ψ := by
    intro s s'
    have hc : IsGeneralIndirectValue G M i c s 0 := by
      refine ⟨Function.update (pick M) i c, ⟨Function.update_self _ _ _, ?_⟩, rfl, fun _ _ => le_rfl⟩
      intro k hk
      rw [Function.update_of_ne hk]
      exact offered M k
    exact ⟨0, 0, hc, hc, le_rfl⟩
  have hle := (hopt i).2.2 ψ hψ (hint _ _)
  rw [value, value] at hle
  have own (f : T → O i) : pick (replaceMenu M i (rangeMenu G.type_nonempty f)) i = f t := by
    have hm := offered (replaceMenu M i (rangeMenu G.type_nonempty f)) i
    unfold replaceMenu at hm
    rw [Function.update_self] at hm
    obtain ⟨s, hs⟩ := hm
    rw [Subsingleton.elim s t] at hs
    exact hs.symm
  have hd (f : T → O i) : d (replaceMenu M i (rangeMenu G.type_nonempty f)) = a := by
    unfold d
    rw [if_neg]
    unfold replaceMenu
    rw [Function.update_self]
    rintro ⟨⟨s, hsa⟩, ⟨s', he⟩⟩
    exact hab (hsa.symm.trans ((congrArg f (Subsingleton.elim s s')).trans he))
  have hf : φ i t ∈ ({a,b} : Set A) := hMi ▸ hφ i (show φ i t ∈ Set.range (φ i) from ⟨t, rfl⟩)
  have hz : φ i t u = false := by
    rcases hf with he | he
    · rw [he]
    · change φ i t = b at he
      rw [he]
      simp [b, u]
  unfold reward at hle
  have hj (f : T → O i) : pick (replaceMenu M i (rangeMenu G.type_nonempty f)) j = a :=
    (pj _ (by simp [replaceMenu, hij])).trans (hd f)
  rw [own, own, hj, hj] at hle
  norm_num [hz, ψ, c, a] at hle

theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type} {O : ι → Type}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O)
    (hpbe : IsGeneralPBE G M σ),
    ((IsPureAgentStrategy σ → IIA1 σ →
      ∃ φstar : (i : ι) → T → O i,
        (∀ i, (rangeMenu G.type_nonempty (φstar i)).carrier ⊆ (M i).carrier) ∧
        ∀ i, P4Optimal G σ M i (φstar i)) ∧
     (IIA2 σ → ∀ C : ConditionalSystem σ, MixedAlignment G σ M C →
      ∃ φstar : (i : ι) → T → O i,
        (∀ i, (rangeMenu G.type_nonempty (φstar i)).carrier ⊆ (M i).carrier) ∧
        ∀ i, P4Optimal G σ M i (φstar i)))) :=
  uniformCounterexample.{0, 0, 0}
