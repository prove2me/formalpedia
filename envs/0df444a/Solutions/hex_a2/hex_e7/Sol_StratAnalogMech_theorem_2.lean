-- Prove2me | solution 1 for StratAnalogMech.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:45:00.857302+00:00
-- url     : https://prove2.me/submissions/4b9f3f17-5e22-49ab-97be-a7e94e8ffc42

import Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
import Theorems.hex_c9.hex_7b.Thm_StratAnalogMech_interim_relabel
open MeasureTheory ProbabilityTheory StratAnalogMech
variable {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
  {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
  {X X' : Mechanism E} {α : ∀ i, X.A i ≃ᵐ X'.A i} {τ : ∀ i, T i ≃ᵐ T i}

private noncomputable abbrev pay (X : Mechanism E) (i : I) (t : T i) (a : X.Profile) := ∫ y, E.u i t y ∂X.Φ a
private lemma pay_sm (X : Mechanism E) (i : I) (t : T i) : StronglyMeasurable (pay X i t) :=
  (E.measurable_u i t).stronglyMeasurable.integral_kernel

private lemma act_m : Measurable (actionMap α) :=
  measurable_pi_lambda _ fun j => (α j).measurable.comp (measurable_pi_apply j)

private lemma liftMix (h : IsStratAnalogousVia X X' α τ) (i : I) (t : T i)
    {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (a : S → X.Profile) (ha : Measurable a)
    (u : FiniteEU E X i (τ i t) (μ.map a))
    (v : FiniteEU E X' i t (μ.map (actionMap α ∘ a))) :
    Closure (analogySet X X' α τ) ⟨i,X,τ i t,μ.map a,X',t,μ.map (actionMap α ∘ a),
      Measure.isProbabilityMeasure_map ha.aemeasurable,
      Measure.isProbabilityMeasure_map (act_m.comp ha).aemeasurable,u,v⟩ := by
  let b := actionMap α ∘ a
  have hb : Measurable b := act_m.comp ha
  have mix := Closure.mix (L := analogySet X X' α τ) (j := i) (X := X) (X' := X')
    (t := τ i t) (t' := t) S μ (fun s => Measure.dirac (a s)) (fun s => Measure.dirac (b s))
    (Measure.measurable_dirac.comp ha) (Measure.measurable_dirac.comp hb)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun s => (h.1 i t (a s)).1) (fun s => (h.1 i t (a s)).2)
    (fun s => Closure.base ⟨i,t,a s,_,_,_,_,rfl⟩)
  simp only [Measure.bind_dirac_eq_map μ ha, Measure.bind_dirac_eq_map μ hb] at mix
  exact mix (Measure.isProbabilityMeasure_map ha.aemeasurable) (Measure.isProbabilityMeasure_map hb.aemeasurable) u v

private lemma truthClosed {L : Set (Analogy E)} (h : IsValid L) :
    ClosedUnder L (trueComparisons E) := by
  intro j X X' t t' a b c d pa pb pc pd fa fb fc fd h₁ h₂ hr
  apply h _ (Set.Subset.refl _)
  intro R hR
  exact hR.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ (hR.1 hr)

private lemma inner_ok {X : Mechanism E} {i : I} {t : T i} {a : X.Profile}
    (h : FiniteEU E X i t (pure X a)) : Integrable (E.u i t) (X.Φ a) :=
  (ae_dirac_iff (measurableSet_integrable (E.measurable_u i t).stronglyMeasurable)).mp h.1

private lemma bool_fin (X : Mechanism E) (i : I) (t : T i) (a : Bool → X.Profile)
    (h : ∀ b, FiniteEU E X i t (pure X (a b))) (p : unitInterval) :
    FiniteEU E X i t ((bernoulliMeasure true false p).map a) := by
  have ha : Measurable a := measurable_of_finite _
  constructor
  · exact (ae_map_iff ha.aemeasurable (measurableSet_integrable (E.measurable_u i t).stronglyMeasurable)).2
      (.of_forall fun b => inner_ok (h b))
  · exact (integrable_map_measure (pay_sm X i t).aestronglyMeasurable ha.aemeasurable).2
      (integrable_bernoulliMeasure _ _ p _)

private lemma bool_pay (X : Mechanism E) (i : I) (t : T i) (a : Bool → X.Profile)
    (p : unitInterval) :
    EU E X i t ((bernoulliMeasure true false p).map a) =
    (p : ℝ) * pay X i t (a true) + (1-p : ℝ) * pay X i t (a false) := by
  unfold EU
  rw [integral_map (measurable_of_finite a).aemeasurable (pay_sm X i t).aestronglyMeasurable,
      integral_bernoulliMeasure]
  rfl

private lemma binaryOrder (h : IsStratAnalogousVia X X' α τ) (i : I) (t : T i)
    (a b : Bool → X.Profile) (p : unitInterval) :
    let f := pay X i (τ i t)
    let g := pay X' i t ∘ actionMap α
    ((p : ℝ) * f (a true) + (1-p : ℝ) * f (a false) ≤ p * f (b true) + (1-p : ℝ) * f (b false)) ↔
      (p * g (a true) + (1-p : ℝ) * g (a false) ≤ p * g (b true) + (1-p : ℝ) * g (b false)) := by
  have cl (z : Bool → X.Profile) := liftMix h i t (bernoulliMeasure true false p) z
    (measurable_of_finite _) (bool_fin _ _ _ _ (fun k => (h.1 i t (z k)).1) p)
    (bool_fin _ _ _ _ (fun k => (h.1 i t (z k)).2) p)
  dsimp only
  simp only [Function.comp_apply]
  have ea := bool_pay X' i t (actionMap α ∘ a) p
  have eb := bool_pay X' i t (actionMap α ∘ b) p
  simp only [Function.comp_apply] at ea eb
  rw [← bool_pay X i (τ i t) a p, ← bool_pay X i (τ i t) b p,
    ← ea, ← eb]
  constructor
  · exact truthClosed h.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cl b) (cl a)
  · exact truthClosed h.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.symm (cl b)) (.symm (cl a))

private lemma affinePay (h : IsStratAnalogousVia X X' α τ) (i : I) (t : T i) :
    ∃ k c : ℝ, 0 < k ∧ ∀ a, pay X' i t (actionMap α a) = k * pay X i (τ i t) a + c := by
  let f := pay X i (τ i t)
  let g := pay X' i t ∘ actionMap α
  change ∃ k c : ℝ, 0 < k ∧ ∀ a, g a = k * f a + c
  have ord (x y : X.Profile) : f x ≤ f y ↔ g x ≤ g y := by
    simpa [f,g] using binaryOrder h i t (fun _ => x) (fun _ => y) 1
  have line (x y z : X.Profile) (hxy : f x ≤ f y) (hyz : f y ≤ f z) (hxz : f x < f z) :
      (f z - f x) * (g y - g x) = (f y - f x) * (g z - g x) := by
    let p : unitInterval := ⟨(f y - f x) / (f z - f x),
      div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxz.le),
      (div_le_one (sub_pos.mpr hxz)).2 (by linarith)⟩
    have hp : (p : ℝ) * (f z - f x) = f y - f x := div_mul_cancel₀ _ (sub_ne_zero.mpr hxz.ne')
    let a (b : Bool) := if b then z else x
    have e : (p : ℝ) * f z + (1-p : ℝ) * f x = p * f y + (1-p : ℝ) * f y := by linarith
    have u : p * g z + (1-p : ℝ) * g x ≤ p * g y + (1-p : ℝ) * g y := by
      simpa [a,f,g] using (binaryOrder h i t a (fun _ => y) p).1 (by simpa [a,f] using e.le)
    have v : p * g y + (1-p : ℝ) * g y ≤ p * g z + (1-p : ℝ) * g x := by
      simpa [a,f,g] using (binaryOrder h i t (fun _ => y) a p).1 (by simpa [a,f] using e.ge)
    have hh : g y - g x = (p : ℝ) * (g z - g x) := by linarith
    rw [hh, ← hp]
    ring
  by_cases ex : ∃ x y, f x < f y
  · obtain ⟨x,y,hxy⟩ := ex
    let k := (g y - g x) / (f y - f x)
    have hk : k * (f y - f x) = g y - g x := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')
    refine ⟨k,g x - k * f x, div_pos (sub_pos.mpr (lt_of_not_ge (fun q => hxy.not_ge ((ord y x).2 q)))) (sub_pos.mpr hxy),?_⟩
    intro z
    have hh : (f y - f x) * (g z - g x) = (f z - f x) * (g y - g x) := by
      rcases le_total (f z) (f x) with hz | hz
      · nlinarith only [line z x y hz hxy.le (hz.trans_lt hxy)]
      · rcases le_total (f z) (f y) with hl | hl
        · exact line x z y hz hl hxy
        · nlinarith only [line x y z hxy.le hl (hxy.trans_le hl)]
    rw [← hk] at hh
    exact (mul_left_cancel₀ (sub_ne_zero.mpr hxy.ne') (show (f y-f x) * g z = (f y-f x) * (k*f z + (g x-k*f x)) by nlinarith only [hh]))
  · push_neg at ex
    cases isEmpty_or_nonempty X.Profile with
    | inl he => exact ⟨1,0,one_pos,fun a => isEmptyElim a⟩
    | inr he =>
      obtain ⟨x⟩ := he
      refine ⟨1,g x - f x,one_pos,fun a => ?_⟩
      have hf := le_antisymm (ex x a) (ex a x)
      have hg := le_antisymm ((ord _ _).1 (ex x a)) ((ord _ _).1 (ex a x))
      linarith

private lemma finiteTransfer (h : IsStratAnalogousVia X X' α τ) (i : I) (t : T i)
    (μ : Measure X.Profile) [IsProbabilityMeasure μ] :
    FiniteEU E X i (τ i t) μ ↔ FiniteEU E X' i t (μ.map (actionMap α)) := by
  obtain ⟨k,c,hk,he⟩ := affinePay h i t
  have old := Filter.Eventually.of_forall (f := MeasureTheory.ae μ) (fun a => inner_ok (h.1 i t a).1)
  have new := (ae_map_iff act_m.aemeasurable (measurableSet_integrable (E.measurable_u i t).stronglyMeasurable)).2
    (Filter.Eventually.of_forall (f := MeasureTheory.ae μ) fun a => inner_ok (h.1 i t a).2)
  change (_ ∧ Integrable (pay X i (τ i t)) μ) ↔ (_ ∧ Integrable (pay X' i t) _)
  rw [and_iff_right old, and_iff_right new, integrable_map_measure (pay_sm _ _ _).aestronglyMeasurable act_m.aemeasurable]
  change _ ↔ Integrable (fun a => pay X' i t (actionMap α a)) μ
  simp_rw [he]
  rw [integrable_add_const_iff, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk.ne')]

private lemma mappedClosure (h : IsStratAnalogousVia X X' α τ) (i : I) (t : T i)
    (μ : Measure X.Profile) [p : IsProbabilityMeasure μ] (u : FiniteEU E X i (τ i t) μ) :
    Closure (analogySet X X' α τ) ⟨i,X,τ i t,μ,X',t,μ.map (actionMap α),p,
      Measure.isProbabilityMeasure_map act_m.aemeasurable,u,(finiteTransfer h i t μ).1 u⟩ := by
  simpa using liftMix h i t μ id measurable_id (by simpa using u)
    (by simpa using (finiteTransfer h i t μ).1 u)

private lemma merge_m {Z : I → Type} [∀ i, MeasurableSpace (Z i)] (i : I) :
    Measurable (fun p : Z i × Others Z i => merge i p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  by_cases hj : j = i
  · subst j
    simpa [merge] using (measurable_fst : Measurable (Prod.fst : Z i × Others Z i → _))
  · simp only [merge,dif_neg hj]
    exact (measurable_pi_apply (⟨j,hj⟩ : {j // j ≠ i})).comp
      (measurable_snd : Measurable (Prod.snd : Z i × Others Z i → _))

private lemma profileMap (F : Prior T) (σ : Strategy X) (i : I) (t : T i)
    (B : Measure (X.A i)) [IsProbabilityMeasure B]
    [IsProbabilityMeasure (othersLaw X σ (F.push τ) i (τ i t))] :
    prodProfile i (B.map (α i)) (othersLaw X' (relabelStrategy α τ σ) F i t) =
      (prodProfile i B (othersLaw X σ (F.push τ) i (τ i t))).map (actionMap α) := by
  let f (a : Others X.A i) (j : {j // j ≠ i}) := α j.val (a j)
  have hf : Measurable f := measurable_pi_lambda _ fun j => (α j.val).measurable.comp (measurable_pi_apply j)
  rw [interim_relabel α τ]
  unfold prodProfile
  rw [Measure.map_prod_map _ _ (α i).measurable hf, Measure.map_map (merge_m i) ((α i).measurable.prodMap hf),
    Measure.map_map act_m (merge_m i)]
  congr 1
  funext p j
  by_cases hj : j = i
  · subst j
    simp [Function.comp_def,merge,actionMap]
  · simp [Function.comp_def,merge,actionMap,hj,f]
private lemma measurableJoint (σ : Strategy X) (i : I) :
    Measurable (fun s : Others T i => Measure.pi (fun j : {j // j ≠ i} => σ.σ j (s j))) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨v,hv,rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun j _ =>
    ((σ.σ j).measurable_coe (hv j (Set.mem_univ j))).comp (measurable_pi_apply j)


private lemma othersProb (F : Prior T) (hF : F.IsValid) (σ : Strategy X) (i : I) (t : T i)
    (τ : ∀ j, T j ≃ᵐ T j) : IsProbabilityMeasure (othersLaw X σ (F.push τ) i (τ i t)) := by
  haveI := hF.2.1 i
  haveI : IsMarkovKernel ((F.push τ).cond i) := by
    simp only [Prior.push, Kernel.mapOfMeasurable_eq_map]
    apply Kernel.IsMarkovKernel.map
    fun_prop
  exact isProbabilityMeasure_bind (measurableJoint σ i).aemeasurable (.of_forall fun _ => inferInstance)

private lemma profileProb (i : I) (B : Measure (X.A i)) (ν : Measure (Others X.A i))
    [IsProbabilityMeasure B] [IsProbabilityMeasure ν] : IsProbabilityMeasure (prodProfile i B ν) :=
  Measure.isProbabilityMeasure_map (merge_m i).aemeasurable

private lemma inverseDev (i : I) (D : Measure (X'.A i)) [IsProbabilityMeasure D] :
    ∃ B : Measure (X.A i), IsProbabilityMeasure B ∧ D = B.map (α i) := by
  refine ⟨D.map (α i).symm, Measure.isProbabilityMeasure_map (α i).symm.measurable.aemeasurable, ?_⟩
  simp [Measure.map_map (α i).measurable (α i).symm.measurable]

private lemma comparisons (h : IsStratAnalogousVia X X' α τ) (F : Prior T) (hF : F.IsValid)
    (σ : Strategy X) (i : I) (t : T i) (B : Measure (X.A i)) [IsProbabilityMeasure B] :
    let σ' := relabelStrategy α τ σ
    let ν := othersLaw X σ (F.push τ) i (τ i t)
    let ν' := othersLaw X' σ' F i t
    let A := prodProfile i (σ.σ i (τ i t)) ν
    let D := prodProfile i B ν
    let A' := prodProfile i (σ'.σ i t) ν'
    let D' := prodProfile i (B.map (α i)) ν'
    ∀ (u : FiniteEU E X i (τ i t) A) (v' : FiniteEU E X' i t D'),
      ∃ (v : FiniteEU E X i (τ i t) D) (u' : FiniteEU E X' i t A')
        (p : IsProbabilityMeasure A) (q : IsProbabilityMeasure D)
        (p' : IsProbabilityMeasure A') (q' : IsProbabilityMeasure D'),
        ∀ R : Set (Comparison E), ClosedUnder (analogySet X X' α τ) R →
        (⟨i,X,τ i t,A,D,p,q,u,v⟩ : Comparison E) ∈ R →
        (⟨i,X',t,A',D',p',q',u',v'⟩ : Comparison E) ∈ R := by
  dsimp only
  haveI := othersProb F hF σ i t τ
  have eqA : (relabelStrategy α τ σ).σ i t = (σ.σ i (τ i t)).map (α i) := rfl
  rw [eqA,profileMap F σ i t,profileMap F σ i t]
  intro u v'
  haveI := profileProb (X := X) i (σ.σ i (τ i t)) (othersLaw X σ (F.push τ) i (τ i t))
  haveI := profileProb (X := X) i B (othersLaw X σ (F.push τ) i (τ i t))
  have v := (finiteTransfer h i t _).2 v'
  have u' := (finiteTransfer h i t _).1 u
  refine ⟨v,u',inferInstance,inferInstance,Measure.isProbabilityMeasure_map act_m.aemeasurable,
    Measure.isProbabilityMeasure_map act_m.aemeasurable,fun R H => ?_⟩
  exact H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mappedClosure h i t _ u) (mappedClosure h i t _ v)

theorem solution {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
    {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}
    (X X' : Mechanism E) (α : ∀ i, X.A i ≃ᵐ X'.A i) (τ : ∀ i, T i ≃ᵐ T i)
    (hXX' : IsStratAnalogousVia X X' α τ) (F : Prior T) (hF : F.IsValid) (σ : Strategy X) :
    (IsBNE X (F.push τ) σ → IsBNE X' F (relabelStrategy α τ σ)) ∧
      ∀ 𝔈 : I → Set (Set (Awareness E)), IsEntertainmentFamilies 𝔈 →
        IsCKEquilibrium 𝔈 X (F.push τ) σ → IsCKReasoning 𝔈 (analogySet X X' α τ) →
          IsCKEquilibrium 𝔈 X' F (relabelStrategy α τ σ) := by
  have transfer : IsBNE X (F.push τ) σ → IsBNE X' F (relabelStrategy α τ σ) := by
    intro H i t
    haveI := othersProb F hF σ i t τ
    obtain ⟨u,dev⟩ := H i (τ i t)
    constructor
    · change FiniteEU _ _ _ _ (prodProfile i ((σ.σ i (τ i t)).map (α i)) _)
      rw [profileMap F σ i t]
      haveI := profileProb (X := X) i (σ.σ i (τ i t)) (othersLaw X σ (F.push τ) i (τ i t))
      exact (finiteTransfer hXX' i t _).1 u
    · intro D hD v'
      obtain ⟨B,hB,rfl⟩ := inverseDev (α := α) i D
      obtain ⟨v,_,_,_,_,_,m⟩ := comparisons hXX' F hF σ i t B u v'
      exact m _ (truthClosed hXX'.2) (dev B hB v)
  refine ⟨transfer,?_⟩
  intro fam _ H K
  refine ⟨transfer H.1,?_⟩
  intro i h j S hS ω hω t D hD p₁ p₂ f₁ f₂
  obtain ⟨B,hB,rfl⟩ := inverseDev (α := α) j D
  have u := (H.1 j (τ j t)).1
  obtain ⟨v,_,p,q,_,_,m⟩ := comparisons hXX' F hF σ j t B u f₂
  exact m _ (K i S hS hω h) (H.2 i h j S hS ω hω (τ j t) B hB p q u v)
