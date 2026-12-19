-- Prove2me | solution 1 for RobustTechReg.proposition_4
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:08:09.816478+00:00
-- url     : https://prove2.me/submissions/977307da-3b90-42af-a9ca-adf54fdb6790

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_9c.hex_77.Def_RobustTechReg_augWorstL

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
  carrier := {1}
  isCompact := isCompact_singleton
  nonempty := Set.singleton_nonempty _
  nonneg := by simp
  discrete_or_continuous := Or.inl (Set.finite_singleton _)

private lemma one_level (x : levels.Lvl) : (x : ℝ) = 1 := x.property

private lemma only_level (x y : levels.Lvl) : x = y :=
  Subtype.ext ((one_level x).trans (one_level y).symm)

private lemma zero_belief (P : Measure Ω) [IsProbabilityMeasure P] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (l : Ω → L.Lvl) :
    belief (economy P) F l = 0 := condExp_zero

private lemma identity_pref (P : Measure Ω) [IsProbabilityMeasure P] :
    value ∈ AgentPrefs (economy P).v :=
  ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩

private lemma payoff (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration levels.Lvl ‹MeasurableSpace Ω›) (l : Ω → levels.Lvl) :
    payVal (economy P) F value l = -1 := by
  rw [payVal, zero_belief]
  change (∫ ω, value.ind 0 (l ω) ∂P) = _
  simp [StatePayoff.ind, value, one_level]

universe v w

private lemma expPay {T : Type*} [MeasurableSpace T] (P : Measure T) (r : T → ℝ) :
    eExp P (fun t => ((-Real.exp (r t) : ℝ) : EReal)) =
      -((∫⁻ t, ENNReal.ofReal (Real.exp (r t)) ∂P : ℝ≥0∞) : EReal) := by
  have hp (x : ℝ) : ((-Real.exp x : ℝ) : EReal).toENNReal = 0 := by
    simp [ENNReal.ofReal_eq_zero, (Real.exp_pos x).le]
  unfold eExp
  simp only [hp, lintegral_zero]
  simp [ENNReal.ofReal_eq_zero, (Real.exp_pos _).le]
  intro h
  simp [h]

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1))
    {T : Type v} [MeasurableSpace T] (Q : Measure T) [IsProbabilityMeasure Q]
    {R : Type w} [MeasurableSpace R] [Nonempty R] (f : R → ℝ) (hf : Measurable f)
    (honto : Function.Surjective f) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    {Ω' : Type v} [MeasurableSpace Ω'] {R : Type w} [MeasurableSpace R] [Nonempty R] (S : Setting M L)
    (P' : Measure Ω') [IsProbabilityMeasure P'] (G' : Filtration L.Lvl ‹MeasurableSpace Ω'›)
    (u : StatePayoff) (hu : u ∈ AgentPrefs M.v),
    (⨆ φ ∈ {φ : L.Lvl → (Ω × Ω') → (L.Lvl → R) → EReal | InAugPhi S P' G' φ}, augWorstL S P' u φ) =
      ⨆ φ ∈ {φ : L.Lvl → Ω → EReal | InPhi S φ}, worstL S u φ) := by
  intro claim
  let S := market P ξ hξ hlaw levels
  let G : Filtration levels.Lvl ‹MeasurableSpace T› := MeasureTheory.Filtration.const _ ⊥ bot_le
  let φ : levels.Lvl → (Ω × T) → (levels.Lvl → R) → EReal :=
    fun l _ r => ((Real.exp (f (r l)) - 1 : ℝ) : EReal)
  have hφ : InAugPhi S Q G φ := by
    refine ⟨fun l x r r' h => by simp [φ, h l le_rfl], ?_, ?_, ?_⟩
    · intro l
      let I := {s : levels.Lvl // s ≤ l}
      have hproj : Measurable[reportSigma l] (fun r : levels.Lvl → R => fun s : I => r s.val) :=
        Measurable.of_comap_le le_rfl
      have hev : Measurable[reportSigma l] (fun r : levels.Lvl → R => r l) :=
        (measurable_pi_apply (X := fun _ : I => R) ⟨l, le_rfl⟩).comp hproj
      unfold augSigma
      exact measurable_coe_real_ereal.comp (((hf.comp (hev.comp measurable_snd)).exp).sub_const 1)
    · intro x r
      have h : (fun l => φ l x r) = fun _ => φ levels.bot x r := by
        funext l
        rw [only_level l levels.bot]
      rw [h]
      exact continuous_const.lowerSemicontinuous
    · intro r
      have h (l : levels.Lvl) (x : Ω × T) : φ l x r = φ levels.bot x r := by
        rw [only_level l levels.bot]
      simp only [h]
      exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (μ := P.prod Q) _)
  have obj (F : Learning S) (l : Ω → levels.Lvl) (ρ : levels.Lvl → Ω → R) :
      augAgentObj S Q F value φ l ρ =
        -((∫⁻ x, ENNReal.ofReal (Real.exp (f (ρ levels.bot x.1))) ∂P.prod Q : ℝ≥0∞) : EReal) := by
    rw [← expPay (P.prod Q) (fun x => f (ρ levels.bot x.1))]
    unfold augAgentObj
    congr 1
    funext x
    simp only [zero_belief, Pi.zero_apply, φ, StatePayoff.ind, value, zero_mul, sub_zero,
      one_mul, zero_add, ← EReal.coe_sub, only_level (l x.1) levels.bot, one_level]
    congr 1
    ring
  have no (F : Learning S) : ¬ ∃ l, IsAugLStar S Q F value φ l := by
    rintro ⟨l, ⟨ρ, hl, hm, hb⟩, _⟩
    let cost := fun x : Ω × T => ENNReal.ofReal (Real.exp (f (ρ levels.bot x.1)))
    have hρ : Measurable (ρ levels.bot) := (hm _).mono (F.F.le _) le_rfl
    have pos : 0 < ∫⁻ x, cost x ∂P.prod Q := by
      apply pos_of_ne_zero
      intro h
      have hc : Measurable cost := (hf.comp (hρ.comp measurable_fst)).exp.ennreal_ofReal
      obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hc).mp h).exists
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hx
    obtain ⟨a, _, ha, hsmall⟩ := ENNReal.lt_iff_exists_real_btwn.mp pos
    obtain ⟨r, hr⟩ := honto (Real.log a)
    have h := hb l (fun _ _ => r) hl (fun _ => measurable_const)
    rw [obj, obj, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at h
    simp only [hr, Real.exp_log (ENNReal.ofReal_pos.mp ha), lintegral_const, measure_univ,
      mul_one] at h
    exact hsmall.not_ge h
  have haug : 0 ≤ augWorstL S Q value φ := by
    apply le_iInf
    intro F
    rw [dif_neg (no F)]
  have basic (ψ : levels.Lvl → Ω → EReal) : worstL S value ψ ≤ ((-1 : ℝ) : EReal) := by
    let F : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
    have he : ∃ l, IsLStar S F value ψ l := by
      refine ⟨fun _ => levels.bot, ⟨isStoppingTime_const _ _, fun l _ => ?_⟩,
        fun _ _ => Eventually.of_forall fun _ => (only_level _ _).le⟩
      rw [show l = fun _ => levels.bot from funext fun _ => only_level _ _]
    refine iInf_le_of_le F ?_
    rw [outcome, if_pos he]
    change (payVal (economy P) F.F value _ : EReal) ≤ _
    rw [payoff]
  have h := claim (R := R) S Q G value (identity_pref P)
  have bad : (0 : EReal) ≤ ((-1 : ℝ) : EReal) :=
    (le_iSup₂_of_le φ hφ haug).trans (h.le.trans (iSup₂_le fun ψ _ => basic ψ))
  exact (show ¬ (0 : ℝ) ≤ -1 by norm_num) (EReal.coe_le_coe_iff.mp (by simpa using bad))

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    {Ω' : Type} [MeasurableSpace Ω'] {R : Type} [MeasurableSpace R] [Nonempty R] (S : Setting M L)
    (P' : Measure Ω') [IsProbabilityMeasure P'] (G' : Filtration L.Lvl ‹MeasurableSpace Ω'›)
    (u : StatePayoff) (hu : u ∈ AgentPrefs M.v),
    (⨆ φ ∈ {φ : L.Lvl → (Ω × Ω') → (L.Lvl → R) → EReal | InAugPhi S P' G' φ}, augWorstL S P' u φ) =
      ⨆ φ ∈ {φ : L.Lvl → Ω → EReal | InPhi S φ}, worstL S u φ) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0,0,0} P id measurable_id Measure.map_id P id measurable_id
    Function.surjective_id
