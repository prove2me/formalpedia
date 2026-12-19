-- Prove2me | solution 1 for RobustTechReg.lemma_15
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:08:09.941519+00:00
-- url     : https://prove2.me/submissions/7fbba6b5-f632-4b70-b460-0921a799a553

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_c3.hex_a6.Def_RobustTechReg_IsRDSPE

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

private lemma prohibit (P : Measure Ω) [IsProbabilityMeasure P] {L : TechSpace}
    (S : Setting (economy P) L) : InPhi S (fun _ _ => ⊤) := by
  refine ⟨fun _ => measurable_const, fun _ => continuous_const.lowerSemicontinuous, ?_⟩
  exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (μ := P) _)

private lemma leHigh (x : levels.Lvl) : x ≤ high := by
  rcases splitLevel x with rfl | rfl
  · exact low_lt_high.le
  · exact le_rfl

private lemma botLow : levels.bot = low := by
  rcases splitLevel levels.bot with h | h
  · exact h
  · have hb : levels.bot ≤ low := csInf_le levels.isCompact.bddBelow low.property
    exact (low_lt_high.not_ge (h.ge.trans hb)).elim

private def strategy (i : Fin 2) (h : RDHist levels 2) : levels.Lvl :=
  if i = 0 then h.level else high

private def profile : RDProfile levels Ω 2 := fun i h _ => strategy i h

private lemma plays (ω : Ω) :
    rdPlay profile (RDHist.start levels 2) ω 0 = low ∧
    rdPlay profile (RDHist.start levels 2) ω 1 = high := by
  classical
  let h₀ := RDHist.start levels 2
  let h₁ : RDHist levels 2 := fun i => if i = 0 then some low else none
  have start : h₀.level = low := by
    simp [h₀, RDHist.level, RDHist.start, botLow, Finset.univ_fin2]
  have st : rdStep profile ω h₀ = h₁ := by
    have e : (Finset.univ.filter fun i => h₀ i = none) = {0, 1} := by
      simp [h₀, RDHist.start, Finset.univ_fin2]
    funext i
    fin_cases i <;>
      simp [rdStep, e, profile, strategy, start, Finset.inf'_insert, min_eq_left low_lt_high.le,
        h₁, low_lt_high.ne', show h₀ 0 = none from rfl, show h₀ 1 = none from rfl]
  have next : (Finset.univ.filter fun i => h₁ i = none) = {1} := by
    ext i
    fin_cases i <;> simp [h₁]
  change (rdStep profile ω (rdStep profile ω h₀) 0).getD levels.bot = low ∧
    (rdStep profile ω (rdStep profile ω h₀) 1).getD levels.bot = high
  rw [st]
  simp [rdStep, next, profile, strategy, show h₁ 0 = some low from rfl, show h₁ 1 = none from rfl]

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (F : Learning S) (φ : L.Lvl → Ω → EReal) (hφ : InPhi S φ)
    (n : ℕ) (β : Fin (n + 1) → ℝ) (hβ : StrictAnti β) (hβpos : ∀ i, 0 < β i)
    (σ : RDProfile L Ω (n + 1)) (hσ : IsRDSPE S F φ β σ)
    (hφmax : ∀ i : Fin (n + 1), ∀ᵐ ω ∂M.P,
      φ (Finset.univ.sup' Finset.univ_nonempty (rdPlay σ (RDHist.start L (n + 1)) ω)) ω ≤
        φ (rdPlay σ (RDHist.start L (n + 1)) ω i) ω),
    (∀ i j : Fin (n + 1), ∀ᵐ ω ∂M.P,
      rdPlay σ (RDHist.start L (n + 1)) ω i = rdPlay σ (RDHist.start L (n + 1)) ω j) ∧
    IsOpt S F (repFirmPayoff M.v (β 0)) φ (fun ω => rdPlay σ (RDHist.start L (n + 1)) ω 0)) := by
  intro claim
  let S := market P ξ hξ hlaw levels
  let F : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  let β : Fin 2 → ℝ := fun i => 2 - (i.val : ℝ)
  have hβ : StrictAnti β := by
    intro i j h
    exact sub_lt_sub_left (Nat.cast_lt.mpr h) _
  have hp : ∀ i, 0 < β i := by
    intro i
    fin_cases i <;> norm_num [β]
  let φ : levels.Lvl → Ω → EReal := fun _ _ => ⊤
  have spe : IsRDSPE S F φ β profile := by
    refine ⟨?_, ?_, ?_⟩
    · intro i h ω
      change h.level ≤ strategy i h
      unfold strategy
      split
      · exact le_rfl
      · exact leHigh _
    · intro h i
      obtain ⟨ω⟩ := (Eventually.of_forall (f := ae P) (fun _ => True.intro)).exists
      exact isStoppingTime_const F.F (rdPlay profile h ω i)
    · intro h i _ s _ _ B _
      simp [rdPayoff, φ]
  have he := (claim S F φ (prohibit P S) 1 β hβ hp profile spe
    (fun _ => Eventually.of_forall fun _ => le_rfl)).1 0 1
  obtain ⟨ω, hw⟩ := (show ∀ᵐ ω ∂P, rdPlay profile (RDHist.start levels 2) ω 0 =
    rdPlay profile (RDHist.start levels 2) ω 1 from he).exists
  exact low_lt_high.ne ((plays ω).1.symm.trans (hw.trans (plays ω).2))

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (F : Learning S) (φ : L.Lvl → Ω → EReal) (hφ : InPhi S φ)
    (n : ℕ) (β : Fin (n + 1) → ℝ) (hβ : StrictAnti β) (hβpos : ∀ i, 0 < β i)
    (σ : RDProfile L Ω (n + 1)) (hσ : IsRDSPE S F φ β σ)
    (hφmax : ∀ i : Fin (n + 1), ∀ᵐ ω ∂M.P,
      φ (Finset.univ.sup' Finset.univ_nonempty (rdPlay σ (RDHist.start L (n + 1)) ω)) ω ≤
        φ (rdPlay σ (RDHist.start L (n + 1)) ω i) ω),
    (∀ i j : Fin (n + 1), ∀ᵐ ω ∂M.P,
      rdPlay σ (RDHist.start L (n + 1)) ω i = rdPlay σ (RDHist.start L (n + 1)) ω j) ∧
    IsOpt S F (repFirmPayoff M.v (β 0)) φ (fun ω => rdPlay σ (RDHist.start L (n + 1)) ω 0)) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0} P id measurable_id (Measure.map_id)
