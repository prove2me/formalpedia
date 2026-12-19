-- Prove2me | solution 1 for RobustTechReg.proposition_10
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:43:58.337433+00:00
-- url     : https://prove2.me/submissions/950f167e-1c2b-4805-a2bd-e4e99938862d

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

private def value : StatePayoff := ⟨id, fun x => -x⟩

private def economy (P : Measure Ω) [IsProbabilityMeasure P] : Model Ω where
  P := P
  isProb := inferInstance
  θ := 0
  θ_meas := measurable_const
  θ_binary := fun _ => Or.inl rfl
  v := value
  hv := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => neg_lt_neg h,
    contDiff_id.contDiffOn, contDiff_id.neg.contDiffOn, rfl, neg_zero⟩

private def market (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) (L : TechSpace) :
    Setting (economy P) L where
  G := MeasureTheory.Filtration.const _ ⊥ bot_le
  G_rc := by
    intro l
    refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
    exact iSup_le fun _ => iSup_le fun _ => le_rfl
  signal := by
    refine ⟨0, fun _ _ => 0, fun _ => measurable_const, fun _ _ => continuousWithinAt_const, ?_⟩
    intro l
    change (⊥ : MeasurableSpace Ω) = _
    simp [MeasurableSpace.comap_const]
  absCont := by simp [Model.prior, economy]
  adverse := by simp [Model.prior, economy]
  rich := by
    refine ⟨ξ, hξ, hlaw, ?_⟩
    change Indep _ (MeasurableSpace.comap (fun _ : Ω => (0 : ℝ)) _ ⊔ ⨆ _ : L.Lvl, ⊥) P
    simpa [MeasurableSpace.comap_const] using (indep_bot_right (MeasurableSpace.comap ξ inferInstance) (μ := P))

private def levels : TechSpace where
  carrier := {0, 1}
  isCompact := (Set.finite_singleton (1 : ℝ)).insert 0 |>.isCompact
  nonempty := ⟨0, by simp⟩
  nonneg := by simp [Set.insert_subset_iff]
  discrete_or_continuous := Or.inl ((Set.finite_singleton _).insert _)

private def low : levels.Lvl := ⟨0, by simp [levels]⟩
private def high : levels.Lvl := ⟨1, by simp [levels]⟩

private lemma splitLevel (x : levels.Lvl) : x = low ∨ x = high := by
  rcases x.property with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

private lemma low_lt_high : low < high := show (0 : ℝ) < 1 from zero_lt_one

private instance : Finite levels.Lvl := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
private instance : DiscreteTopology levels.Lvl := Finite.instDiscreteTopology

private lemma zero_belief (P : Measure Ω) [IsProbabilityMeasure P] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (l : Ω → L.Lvl) :
    belief (economy P) F l = 0 := condExp_zero

private lemma identity_pref (P : Measure Ω) [IsProbabilityMeasure P] :
    value ∈ AgentPrefs (economy P).v :=
  ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩

private lemma le_low (x : levels.Lvl) : x ≤ low ↔ x = low := by
  rcases splitLevel x with rfl|rfl <;> simp [low_lt_high.not_ge, low_lt_high.ne']

private lemma low_event (F : Filtration levels.Lvl ‹MeasurableSpace Ω›)
    {l : Ω → levels.Lvl} (hl : IsStopLevel F l) : MeasurableSet[F low] {ω | l ω = low} := by
  simpa [le_low] using IsStoppingTime.measurableSet_le hl low

private lemma nonpos (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration levels.Lvl ‹MeasurableSpace Ω›) (l : Ω → levels.Lvl) :
    payVal (economy P) F (economy P).v l ≤ 0 := by
  rw [payVal, zero_belief]
  apply integral_nonpos
  intro ω
  change value.ind 0 (l ω) ≤ 0
  simpa [StatePayoff.ind, value] using (show (0 : ℝ) ≤ l ω from levels.nonneg (l ω).property)

private lemma payLow (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration levels.Lvl ‹MeasurableSpace Ω›) (l : Ω → levels.Lvl)
    (hl : ∀ᵐ ω ∂P, l ω = low) : payVal (economy P) F (economy P).v l = 0 := by
  rw [payVal, zero_belief]
  change (∫ ω, value.ind 0 (l ω) ∂P) = 0
  rw [← integral_zero Ω ℝ (μ := P)]
  apply integral_congr_ae
  filter_upwards [hl] with ω hw
  rw [hw]
  simp [StatePayoff.ind, value, low]

private lemma payHigh (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration levels.Lvl ‹MeasurableSpace Ω›) :
    payVal (economy P) F (economy P).v (fun _ => high) = -1 := by
  rw [payVal, zero_belief]
  change (∫ _ : Ω, value.ind 0 high ∂P) = _
  simp [StatePayoff.ind, value, high]

private lemma uniqueLow (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Setting (economy P) levels) (hG : ∀ x, S.G x = ⊥) :
    IsLBar S (fun _ => low) ∧ UniquePrincipalOpt S := by
  have hp : IsPrincipalOpt S (fun _ => low) := by
    refine ⟨isStoppingTime_const _ _, fun l _ => ?_⟩
    rw [payLow P _ _ (Eventually.of_forall fun _ => rfl)]
    exact nonpos _ _ _
  have eq (l : Ω → levels.Lvl) (hl : IsPrincipalOpt S l) : l = fun _ => low := by
    have hm := low_event S.G hl.1
    rw [hG, MeasurableSpace.measurableSet_bot_iff] at hm
    rcases hm with hm|hm
    · have he : l = fun _ => high := by
        funext ω
        exact (splitLevel _).resolve_left fun h =>
          Set.notMem_empty ω (hm ▸ (show ω ∈ {ω | l ω = low} from h))
      have h := hl.2 _ hp.1
      rw [he, payHigh, payLow P _ _ (Eventually.of_forall fun _ => rfl)] at h
      norm_num at h
    · exact funext fun ω => (show ω ∈ {ω | l ω = low} by rw [hm]; trivial)
  refine ⟨⟨hp, fun l hl => ?_⟩, fun l r hl hr => ?_⟩
  · rw [eq l hl]
    exact Eventually.of_forall fun _ => le_rfl
  · rw [eq l hl, eq r hr]

private def cutoff (x : levels.Lvl) (_ : Ω) : EReal := if x = low then ⊥ else ⊤

private lemma cutInPhi (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Setting (economy P) levels) : InPhi S cutoff := by
  refine ⟨fun _ => measurable_const, fun _ => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
  have h (x : levels.Lvl) (ω : Ω) : (cutoff x ω).toReal = 0 := by
    unfold cutoff
    split <;> simp
  simp only [h]
  exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (μ := P) _)

private lemma cutAdv (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Setting (economy P) levels) (F : Learning S) (u : StatePayoff) :
    0 ≤ advOutcome S F u cutoff := by
  have top : agentObj S F u cutoff (fun _ => low) = ⊤ := by
    simp [agentObj, cutoff, eExp, economy, lintegral_const]
  have ho : ∃ l, IsOpt S F u cutoff l :=
    ⟨fun _ => low, isStoppingTime_const _ _, fun _ _ => top.symm ▸ le_top⟩
  rw [advOutcome, if_pos ho]
  refine le_iInf₂ fun l (hl : IsOpt S F u cutoff l) => ?_
  have hval := hl.2 _ (isStoppingTime_const _ low)
  rw [top] at hval
  have hlow : ∀ᵐ ω ∂P, l ω = low := by
    let f := fun ω => (-(((u.ind (belief (economy P) F.F l ω) (l ω) : ℝ) : EReal) -
      cutoff (l ω) ω)).toENNReal
    have hf (ω : Ω) : f ω = if l ω = low then 0 else ∞ := by
      by_cases h : l ω = low <;> simp [f, cutoff, h]
    have hm : Measurable f := by
      rw [funext hf]
      exact Measurable.ite (F.F.le low _ (low_event F.F hl.1)) measurable_const measurable_const
    have hne : ∫⁻ ω, f ω ∂P ≠ ∞ := by
      intro hi
      unfold agentObj eExp at hval
      split at hval
      · exact top_ne_bot (le_bot_iff.mp hval)
      · rename_i hn
        exact hn hi
    filter_upwards [ae_lt_top hm hne] with ω hw
    by_contra h
    simp [hf, h] at hw
  rw [payLow P _ _ hlow, EReal.coe_zero]

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S),
    UndominatedASSL S (sandbox ℓbar) ∧
      ∀ φ, SolvesDAdv S φ → IsRegular S φ → ¬ EquivMech S φ (sandbox ℓbar) →
        DominatesASSL S (sandbox ℓbar) φ) := by
  intro claim
  let S := market P ξ hξ hlaw levels
  obtain ⟨hb, hu⟩ := uniqueLow P S (fun _ => rfl)
  have bound (F : Learning S) (u : StatePayoff) (φ : levels.Lvl → Ω → EReal) :
      advOutcome S F u φ ≤ 0 := by
    unfold advOutcome
    split
    · rename_i ho
      obtain ⟨l, hl⟩ := ho
      refine iInf₂_le_of_le l hl ?_
      exact_mod_cast nonpos P F.F l
    · exact le_rfl
  have hcut : SolvesDAdv S cutoff := by
    refine ⟨cutInPhi P S, fun φ _ => ?_⟩
    let F : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
    refine le_trans ?_ (le_iInf fun G => le_iInf₂ fun u _ => cutAdv P S G u)
    exact iInf_le_of_le F (iInf₂_le_of_le value (identity_pref P) (bound F value φ))
  have hr : IsRegular S cutoff := by
    refine Eventually.of_forall fun ω => Or.inl ⟨high, ?_, ?_⟩
    · intro a _ b _ hab
      by_cases ha : a = low
      · simp [cutoff, ha]
      · have h : b ≠ low := fun h => ha ((le_low a).mp (hab.trans h.le))
        simp [cutoff, ha, h]
    · intro a ha b _ hab
      have h : a ≠ low := fun h => low_lt_high.not_ge ((Set.mem_Ici.mp ha).trans h.le)
      simp [cutoff, h]
  have hne : ¬ EquivMech S cutoff (sandbox (fun _ => low)) := by
    rintro ⟨α, _, h⟩
    obtain ⟨ω, hw⟩ := (show ∀ᵐ ω ∂P, cutoff low ω = sandbox (fun _ => low) low ω + (α ω : EReal)
      from h (fun _ => low) (isStoppingTime_const _ _)).exists
    simp [cutoff, sandbox] at hw
  obtain ⟨F, u, _, hlt⟩ := ((claim S _ hb hu).2 _ hcut hr hne).2
  exact hlt.not_ge ((bound F u _).trans (cutAdv P S F u))

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S),
    UndominatedASSL S (sandbox ℓbar) ∧
      ∀ φ, SolvesDAdv S φ → IsRegular S φ → ¬ EquivMech S φ (sandbox ℓbar) →
        DominatesASSL S (sandbox ℓbar) φ) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0} P id measurable_id (Measure.map_id)
