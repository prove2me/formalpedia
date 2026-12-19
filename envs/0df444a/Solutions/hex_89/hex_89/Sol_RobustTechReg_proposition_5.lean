-- Prove2me | solution 1 for RobustTechReg.proposition_5
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:21:34.420392+00:00
-- url     : https://prove2.me/submissions/57a6dff0-2d2a-4831-b6a9-00b143fe7bba

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_f9.hex_c4.Def_RobustTechReg_endoWorst

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

private def coin : Measure Bool :=
  ENNReal.ofReal (1/2) • Measure.dirac false + ENNReal.ofReal (1/2) • Measure.dirac true

private instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)]
  norm_num

private def state (b : Bool) : ℝ := if b then 1 else 0

private def model (P : Measure Ω) [IsProbabilityMeasure P] (v : StatePayoff)
    (hv : IsPrincipalPayoff v) : Model (Bool × Ω) where
  P := coin.prod P
  isProb := inferInstance
  θ := fun p => state p.1
  θ_meas := (measurable_of_finite state).comp measurable_fst
  θ_binary := by rintro ⟨_ | _, _⟩ <;> simp [state]
  v := v
  hv := hv

private lemma fairIntegral (P : Measure Ω) [IsProbabilityMeasure P] (f : Bool → ℝ) :
    (∫ p : Bool × Ω, f p.1 ∂coin.prod P) = (f false + f true) / 2 := by
  rw [integral_fun_fst, coin, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · rw [ENNReal.toReal_ofReal (by norm_num)]
    simp
    ring
  all_goals exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private lemma fairPrior (P : Measure Ω) [IsProbabilityMeasure P] (v : StatePayoff)
    (hv : IsPrincipalPayoff v) : (model P v hv).prior = 1/2 := by
  change (∫ p : Bool × Ω, state p.1 ∂coin.prod P) = _
  rw [fairIntegral]
  norm_num [state]

private def blind (L : TechSpace) (Ω : Type u) [m : MeasurableSpace Ω] : Filtration L.Lvl m :=
  MeasureTheory.Filtration.const _ ⊥ bot_le

private lemma stateTrim (P : Measure Ω) [IsProbabilityMeasure P] (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (L : TechSpace) :
    ((model P v hv).stateLaw 0).trim (RobustTechReg.Filtration.top'_le (blind L _)) =
    ((model P v hv).stateLaw 1).trim (RobustTechReg.Filtration.top'_le (blind L _)) := by
  have pos (b : Bool) : (model P v hv).P ((model P v hv).θ ⁻¹' {state b}) ≠ 0 := by
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono (s := ({b} : Set Bool) ×ˢ (Set.univ : Set Ω)) ?_)
    · change 0 < coin.prod P _
      rw [Measure.prod_prod, measure_univ, mul_one]
      cases b <;> norm_num [coin, Measure.dirac_apply]
    · intro x hx
      exact congrArg state (show x.1 = b from hx.1)
  have : IsProbabilityMeasure (model P v hv).P := (model P v hv).isProb
  have i0 : IsProbabilityMeasure ((model P v hv).stateLaw 0) := cond_isProbabilityMeasure (pos false)
  have i1 : IsProbabilityMeasure ((model P v hv).stateLaw 1) := cond_isProbabilityMeasure (pos true)
  refine @Measure.ext _ (RobustTechReg.Filtration.top' (blind L (Bool × Ω))) _ _ ?_
  intro s hs
  rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs]
  have e : RobustTechReg.Filtration.top' (blind L (Bool × Ω)) = ⊥ := by
    change (⨆ _ : L.Lvl, (⊥ : MeasurableSpace (Bool × Ω))) = ⊥
    simp
  rw [e, MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl <;> simp

private def market (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1))
    (v : StatePayoff) (hv : IsPrincipalPayoff v) (L : TechSpace) : Setting (model P v hv) L where
  G := blind L _
  G_rc := by
    intro l
    refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
    exact iSup_le fun _ => iSup_le fun _ => le_rfl
  signal := by
    refine ⟨0, fun _ _ => 0, fun _ => measurable_const, fun _ _ => continuousWithinAt_const, ?_⟩
    intro l
    change (⊥ : MeasurableSpace (Bool × Ω)) = _
    simp [MeasurableSpace.comap_const]
  absCont := by
    intro _ _
    rw [stateTrim]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  adverse := fun _ _ hn => (hn (stateTrim P v hv L).symm).elim
  rich := by
    refine ⟨ξ ∘ Prod.snd, hξ.comp measurable_snd, ?_, ?_⟩
    · change (coin.prod P).map (ξ ∘ Prod.snd) = _
      rw [← Measure.map_map hξ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, hlaw]
    · change Indep _ (MeasurableSpace.comap (fun p : Bool × Ω => state p.1) _ ⊔
        ⨆ _ : L.Lvl, ⊥) (coin.prod P)
      simp only [iSup_bot, sup_bot_eq]
      exact (indepFun_prod (measurable_of_finite state) hξ).symm

private lemma sigma_le {L : TechSpace} (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (l : Ω → L.Lvl) : stopSigma F l ≤ ‹MeasurableSpace Ω› :=
  MeasurableSpace.generateFrom_le fun _ h => (iSup_le F.le) _ h.1

private lemma atConstant {L : TechSpace} (M : Model Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (w : StatePayoff) (l : Ω → L.Lvl) (x : L.Lvl) (h : ∀ᵐ ω ∂M.P, l ω = x) :
    payVal M F w l = w.ind M.prior x := by
  have : IsProbabilityMeasure M.P := M.isProb
  have hi : Integrable (belief M F l) M.P := integrable_condExp
  have hp : (∫ ω, belief M F l ω ∂M.P) = M.prior := integral_condExp (sigma_le F l)
  calc
    _ = ∫ ω, w.ind (belief M F l ω) x ∂M.P := by
      apply integral_congr_ae
      filter_upwards [h] with ω hw
      rw [hw]
    _ = _ := by
      unfold StatePayoff.ind
      have hj : Integrable (fun ω => 1 - belief M F l ω) M.P := (integrable_const _).sub hi
      rw [integral_add (hi.mul_const _) (hj.mul_const _),
        integral_mul_const, integral_mul_const, integral_sub (integrable_const _) hi, hp]
      simp

private lemma blindStops {L : TechSpace} (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (hF : ∀ x, F x = ⊥) (l : Ω → L.Lvl) (hl : IsStopLevel F l) (ω : Ω) :
    l = fun _ => l ω := by
  have h (a b : Ω) : l a ≤ l b := by
    have hm : MeasurableSet[F (l b)] {x | l x ≤ l b} := by
      simpa using IsStoppingTime.measurableSet_le hl (l b)
    rw [hF, MeasurableSpace.measurableSet_bot_iff] at hm
    rcases hm with he|he
    · exact (Set.notMem_empty b (he ▸ (show b ∈ {x | l x ≤ l b} from le_refl (l b)))).elim
    · exact (show a ∈ {x | l x ≤ l b} by rw [he]; trivial)
  exact funext fun a => le_antisymm (h a ω) (h ω a)

private def informed {L : TechSpace} {M : Model Ω} (S : Setting M L) : Learning S where
  F := MeasureTheory.Filtration.const _ _ le_rfl
  rc := by
    intro l
    refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
    exact iSup_le fun _ => iSup_le fun _ => le_rfl
  finer := S.G.le

private lemma fullStop {L : TechSpace} {M : Model Ω} (S : Setting M L)
    (l : Ω → L.Lvl) (hl : ∀ x, MeasurableSet {ω | l ω ≤ x}) :
    IsStopLevel (informed S).F l := by
  intro x
  change MeasurableSet {ω | (↑(l ω) : WithTop L.Lvl) ≤ ↑x}
  simpa using hl x

private lemma fullBelief {L : TechSpace} {M : Model Ω} (S : Setting M L)
    (l : Ω → L.Lvl) (hl : ∀ x, MeasurableSet {ω | l ω ≤ x}) :
    belief M (informed S).F l = M.θ := by
  have : IsProbabilityMeasure M.P := M.isProb
  have e : stopSigma (informed S).F l = ‹MeasurableSpace Ω› := by
    refine le_antisymm (sigma_le _ _) ?_
    intro t ht
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨(le_iSup (informed S).F L.bot) t ht, fun x => ht.inter (hl x)⟩
  have hi : Integrable M.θ M.P := by
    refine (integrable_const (1 : ℝ)).mono' M.θ_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by rcases M.θ_binary ω with h|h <;> simp [h]
  rw [belief, e]
  exact condExp_of_stronglyMeasurable le_rfl M.θ_meas.stronglyMeasurable hi

private lemma expectation {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  have hn : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ∞ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne, EReal.coe_ennreal_toReal hn]
  simp [eExp, ← EReal.coe_neg, hn]

private lemma expectation_mono {P : Measure Ω} {X Y : Ω → EReal} (h : ∀ ω, X ω ≤ Y ω) :
    eExp P X ≤ eExp P Y := by
  have hpos : (∫⁻ ω, (X ω).toENNReal ∂P) ≤ ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (h ω)
  have hneg : (∫⁻ ω, (-Y ω).toENNReal ∂P) ≤ ∫⁻ ω, (-X ω).toENNReal ∂P :=
    lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (h ω))
  unfold eExp
  split
  · exact bot_le
  · rename_i hx
    rw [if_neg (fun he => hx (top_unique (he.ge.trans hneg)))]
    exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos)
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg))

private lemma binaryInt (M : Model Ω) : Integrable M.θ M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  refine (integrable_const (1 : ℝ)).mono' M.θ_meas.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by rcases M.θ_binary ω with h|h <;> simp [h]

private def levels : TechSpace where
  carrier := Set.Icc 0 1
  isCompact := isCompact_Icc
  nonempty := ⟨0, by simp⟩
  nonneg := Set.Icc_subset_Ici_self
  discrete_or_continuous := Or.inr ⟨0, 1, zero_le_one, rfl⟩

private def low : levels.Lvl := ⟨0, by simp [levels]⟩

private def value : StatePayoff := ⟨id, fun x => -2*x⟩

private lemma principal : IsPrincipalPayoff value := by
  refine ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => mul_lt_mul_of_neg_left h (by norm_num),
    contDiff_id.contDiffOn, (contDiff_const.mul contDiff_id).contDiffOn,
    rfl, by simp [value]⟩

private lemma direct (M : Model Ω) (hv : M.v = value) (hp : M.prior = 1/2)
    (S : Setting M levels) (hG : ∀ x, S.G x = ⊥) : IsLBar S (fun _ => low) := by
  have : IsProbabilityMeasure M.P := M.isProb
  obtain ⟨ω, _⟩ := (Eventually.of_forall (f := ae M.P) (fun _ => True.intro)).exists
  have pay (x : levels.Lvl) : payVal M S.G M.v (fun _ => x) = -(x : ℝ)/2 := by
    rw [atConstant M S.G _ _ x (Eventually.of_forall fun _ => rfl), hp, hv]
    simp only [value, StatePayoff.ind, id_eq]
    ring
  have pb : IsPrincipalOpt S (fun _ => low) := by
    refine ⟨isStoppingTime_const _ _, fun l hl => ?_⟩
    rw [blindStops S.G hG l hl ω, pay, pay]
    change -(l ω : ℝ) / 2 ≤ -(0 : ℝ)/2
    linarith [(show (0 : ℝ) ≤ l ω from (l ω).property.1)]
  refine ⟨pb, fun l hl => ?_⟩
  have h := hl.2 _ pb.1
  have e := blindStops S.G hG l hl.1 ω
  rw [e, pay, pay] at h
  rw [e]
  refine Eventually.of_forall fun _ => ?_
  change (l ω : ℝ) ≤ low
  linarith

private def perfect (M : Model Ω) (ω : Ω) : levels.Lvl :=
  ⟨M.θ ω, by rcases M.θ_binary ω with h|h <;> simp [levels, h]⟩

private lemma perfectMeas (M : Model Ω) (x : levels.Lvl) :
    MeasurableSet {ω | perfect M ω ≤ x} := by
  change MeasurableSet {ω | M.θ ω ≤ (x : ℝ)}
  exact measurableSet_le M.θ_meas measurable_const

private lemma stopMeas {F : Filtration levels.Lvl ‹MeasurableSpace Ω›}
    (l : Ω → levels.Lvl) (hl : IsStopLevel F l) :
    Measurable[stopSigma F l] (fun ω => (l ω : ℝ)) := by
  apply measurable_of_Iic
  intro t
  by_cases hn : t < 0
  · have he : (fun ω => (l ω : ℝ)) ⁻¹' Set.Iic t = ∅ := by
      ext ω
      exact iff_false_intro (not_le.mpr (hn.trans_le (l ω).property.1))
    rw [he]; simp
  by_cases ht : 1 < t
  · have he : (fun ω => (l ω : ℝ)) ⁻¹' Set.Iic t = Set.univ := by
      ext ω
      exact iff_true_intro ((l ω).property.2.trans ht.le)
    rw [he]; exact MeasurableSet.univ
  let x : levels.Lvl := ⟨t, le_of_not_gt hn, le_of_not_gt ht⟩
  have h (y : levels.Lvl) : MeasurableSet[F y] {ω | l ω ≤ y} := by
    simpa using IsStoppingTime.measurableSet_le hl y
  change MeasurableSet[stopSigma F l] {ω | l ω ≤ x}
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨(le_iSup F x) _ (h x), fun y => ?_⟩
  have he : {ω | l ω ≤ x} ∩ {ω | l ω ≤ y} = {ω | l ω ≤ min x y} := by ext; simp
  rw [he]
  exact F.mono (min_le_right _ _) _ (h _)

private def realized (M : Model Ω) (l : Ω → levels.Lvl) (ω : Ω) : ℝ :=
  3 * ((l ω : ℝ) * M.θ ω) - 2 * (l ω : ℝ)

private lemma realize (M : Model Ω) (F : Filtration levels.Lvl ‹MeasurableSpace Ω›)
    (l : Ω → levels.Lvl) (hl : IsStopLevel F l) :
    Integrable (indRV M F value l) M.P ∧ Integrable (realized M l) M.P ∧
    payVal M F value l = ∫ ω, realized M l ω ∂M.P := by
  have : IsProbabilityMeasure M.P := M.isProb
  let x := fun ω => (l ω : ℝ)
  have hm : Measurable[stopSigma F l] x := stopMeas l hl
  have ha : AEStronglyMeasurable x M.P := (hm.mono (sigma_le F l) le_rfl).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂M.P, ‖x ω‖ ≤ 1 := by
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x ω from (l ω).property.1)]
    exact (l ω).property.2
  have hx : Integrable x M.P := (integrable_const (1 : ℝ)).mono' ha hb
  have ht : Integrable (x * M.θ) M.P := (binaryInt M).bdd_mul ha hb
  have hμ : Integrable (belief M F l) M.P := integrable_condExp
  have hy : Integrable (x * belief M F l) M.P := hμ.bdd_mul ha hb
  have he : indRV M F value l = fun ω => 3 * (x * belief M F l) ω - 2 * x ω := by
    funext ω
    simp only [indRV, StatePayoff.ind, value, id_eq, x, Pi.mul_apply]
    ring
  have hi : (∫ ω, (x * belief M F l) ω ∂M.P) = ∫ ω, (x * M.θ) ω ∂M.P := by
    rw [← integral_condExp (f := x * M.θ) (sigma_le F l)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable ht (binaryInt M)).symm
  refine ⟨he.symm ▸ ((hy.const_mul 3).sub (hx.const_mul 2)),
    (ht.const_mul 3).sub (hx.const_mul 2), ?_⟩
  change (∫ ω, indRV M F value l ω ∂M.P) = ∫ ω, 3 * (x * M.θ) ω - 2 * x ω ∂M.P
  rw [he, integral_sub (hy.const_mul _) (hx.const_mul _), integral_sub (ht.const_mul _) (hx.const_mul _),
    integral_const_mul, integral_const_mul 3, hi]

private lemma upperPay (M : Model Ω) (F : Filtration levels.Lvl ‹MeasurableSpace Ω›)
    (l : Ω → levels.Lvl) (hl : IsStopLevel F l) :
    payVal M F value l ≤ M.prior ∧
      (M.prior ≤ payVal M F value l → ∀ᵐ ω ∂M.P, l ω ≤ perfect M ω) := by
  obtain ⟨_, hi, he⟩ := realize M F l hl
  have hle : realized M l ≤ M.θ := by
    intro ω
    have h : (l ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (l ω).property
    unfold realized
    rcases M.θ_binary ω with hw|hw <;> rw [hw] <;> linarith [h.1, h.2]
  have hb := integral_mono hi (binaryInt M) hle
  rw [he, Model.prior]
  refine ⟨hb, fun h => ?_⟩
  have hz : ∫ ω, (M.θ - realized M l) ω ∂M.P = 0 := by
    simp only [Pi.sub_apply, integral_sub (binaryInt M) hi]
    exact sub_eq_zero.mpr (le_antisymm h hb)
  have ht := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => sub_nonneg.mpr (hle ω))
    ((binaryInt M).sub hi)).mp hz
  filter_upwards [ht] with ω hw
  change (l ω : ℝ) ≤ M.θ ω
  change M.θ ω - realized M l ω = 0 at hw
  unfold realized at hw
  rcases M.θ_binary ω with hθ|hθ <;> rw [hθ] at hw ⊢ <;> linarith

private def freePlan {M : Model Ω} (S : Setting M levels) (H : ℝ → ℝ) :
    FlowInfoPlan S H (informed S) where
  μ := fun _ => M.θ
  μ_version := by
    intro x
    have : IsProbabilityMeasure M.P := M.isProb
    exact (condExp_of_stronglyMeasurable le_rfl M.θ_meas.stronglyMeasurable (binaryInt M)).symm.eventuallyEq
  μ_rc := fun _ _ => continuousWithinAt_const
  ν := fun _ _ => M.θ
  ν_version := by
    intro x y _
    have h : (informed S).F x ⊔ S.G y = ‹MeasurableSpace Ω› := sup_eq_left.mpr (S.G.le _)
    rw [h]
    have : IsProbabilityMeasure M.P := M.isProb
    exact (condExp_of_stronglyMeasurable le_rfl M.θ_meas.stronglyMeasurable (binaryInt M)).symm.eventuallyEq
  ν_rc := fun _ _ _ _ => continuousWithinAt_const
  Z := fun _ _ => 0
  Z_lim := by intro x; exact Eventually.of_forall fun _ => by simpa using tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] x)
  Z_int := fun _ => integrable_zero _ _ _
  I := fun _ _ => 0
  I_version := by intro x; simp
  I_meas := measurable_const
  I_nonneg := fun _ => Eventually.of_forall fun _ => le_rfl

private lemma costZero {M : Model Ω} (S : Setting M levels) {C H : ℝ → ℝ} (hc : C 0 = 0)
    (l : Ω → levels.Lvl) (ω : Ω) : infoCost C (freePlan S H) l ω = 0 := by
  simp [infoCost, freePlan, hc]

private lemma noTaxUpper {M : Model Ω} (S : Setting M levels) {C H : ℝ → ℝ}
    (F : Learning S) (pl : FlowInfoPlan S H F) (l : Ω → levels.Lvl) (hl : IsStopLevel F.F l) :
    endoObj S value (fun _ _ => 0) C F pl l ≤ (payVal M F.F value l : EReal) := by
  refine le_trans ?_ (expectation (realize M F.F l hl).1).le
  apply expectation_mono
  intro ω
  simp only [indRV, sub_zero]
  let x : EReal := value.ind (belief M F.F l ω) (l ω)
  calc
    _ ≤ x + -(0 : EReal) := add_le_add (le_refl x)
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg (infoCost C pl l ω)))
    _ = x := by simp

private lemma bestPay {M : Model Ω} (S : Setting M levels) {C H : ℝ → ℝ} (hc : C 0 = 0) :
    endoObj S value (fun _ _ => 0) C (informed S) (freePlan S H) (perfect M) = (M.prior : EReal) := by
  have hi := binaryInt M
  refine Eq.trans ?_ (expectation hi)
  unfold endoObj
  congr 1
  funext ω
  rw [fullBelief S _ (perfectMeas M), costZero S hc]
  change ((value.ind (M.θ ω) (M.θ ω) : ℝ) : EReal) - 0 - ((0 : ℝ≥0∞) : EReal) = (M.θ ω : EReal)
  rcases M.θ_binary ω with h|h <;> norm_num [h, value, StatePayoff.ind]

private lemma optimalPay {M : Model Ω} (S : Setting M levels) {C H : ℝ → ℝ} (hc : C 0 = 0)
    (F : Learning S) (l : Ω → levels.Lvl) (ho : IsEndoOpt S value (fun _ _ => 0) H C F l) :
    M.prior ≤ payVal M F.F value l := by
  obtain ⟨hl, pl, hpl⟩ := ho
  apply EReal.coe_le_coe_iff.mp
  rw [← bestPay S (H := H) hc]
  exact le_trans (hpl _ _ _ (fullStop S _ (perfectMeas M))) (noTaxUpper S F pl l hl)

private lemma freeBest {M : Model Ω} (S : Setting M levels) {C H : ℝ → ℝ} (hc : C 0 = 0) :
    IsEndoLStar S value (fun _ _ => 0) H C (informed S) (perfect M) := by
  refine ⟨⟨fullStop S _ (perfectMeas M), freePlan S H, ?_⟩, ?_⟩
  · intro F pl l hl
    rw [bestPay S hc]
    exact (noTaxUpper S F pl l hl).trans (EReal.coe_le_coe_iff.mpr (upperPay M F.F l hl).1)
  · intro F l ho
    exact (upperPay M F.F l ho.1).2 (optimalPay S hc F l ho)

private lemma sandboxPay {M : Model Ω} (hv : M.v = value) (S : Setting M levels) :
    endoWorst S value (sandbox (fun _ => low)) ≤ 0 := by
  let C : ℝ → ℝ := fun _ => 0
  have hc : InfoTech C C := ⟨concaveOn_const _ (convex_Icc _ _), continuousOn_const,
    monotone_const, rfl⟩
  refine iInf_le_of_le C (iInf_le_of_le C (iInf_le_of_le hc ?_))
  unfold endoOutcome
  split
  · rename_i ho
    obtain ⟨F, l, hl⟩ := ho
    refine iInf_le_of_le F (iInf_le_of_le l (iInf_le_of_le hl ?_))
    obtain ⟨hs, pl, hb⟩ := hl.1
    have hbase := hb (informed S) (freePlan S C) (fun _ => low) (isStoppingTime_const _ _)
    have hz : endoObj S value (sandbox (fun _ => low)) C (informed S) (freePlan S C)
        (fun _ => low) = 0 := by
      simp [endoObj, sandbox, StatePayoff.ind, value, low, C, infoCost, eExp]
    rw [hz] at hbase
    have hlow : ∀ᵐ ω ∂M.P, l ω ≤ low := by
      rw [ae_iff]
      by_contra hpos
      let B := {ω | ¬ l ω ≤ low}
      have hm : MeasurableSet B := by
        apply (F.F.le low)
        have h : MeasurableSet[F.F low] {ω | l ω ≤ low} := by
          simpa using IsStoppingTime.measurableSet_le hs low
        exact h.compl
      let X := fun ω => ((value.ind (belief M F.F l ω) (l ω) : ℝ) : EReal) -
        sandbox (fun _ => low) (l ω) ω - ((infoCost C pl l ω : ℝ≥0∞) : EReal)
      have htop : ∫⁻ ω, (-X ω).toENNReal ∂M.P = ∞ := by
        have h : (∫⁻ ω, B.indicator (fun _ => ∞) ω ∂M.P) = ∞ := by
          rw [lintegral_indicator hm, setLIntegral_const, ENNReal.top_mul hpos]
        apply top_unique
        rw [← h]
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ B
        · have he : ¬ l ω ≤ low := hω
          simp [X, sandbox, he, hω]
        · simp [hω]
      change 0 ≤ eExp M.P X at hbase
      rw [eExp, if_pos htop] at hbase
      exact (not_le_of_gt (EReal.bot_lt_coe 0)) (by simpa using hbase)
    have he : ∀ᵐ ω ∂M.P, l ω = low := hlow.mono fun ω hw =>
      le_antisymm hw (show low ≤ l ω from (l ω).property.1)
    rw [atConstant M F.F _ l low he, hv]
    simp [value, StatePayoff.ind, low]
  · exact le_rfl

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (hL : ∃ a b : ℝ, a < b ∧ L.carrier = Set.Icc a b)
    (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar),
    (∀ u ∈ AgentPrefs M.v, InPhi S (sandbox ℓbar) ∧
      ∀ φ, InPhi S φ → endoWorst S u φ ≤ endoWorst S u (sandbox ℓbar)) ∧
    (InPhi S (sandbox ℓbar) ∧ ∀ φ, InPhi S φ → endoWorstD S φ ≤ endoWorstD S (sandbox ℓbar))) := by
  intro claim
  let M := model P value principal
  let S := market P ξ hξ hlaw value principal levels
  have prob : IsProbabilityMeasure M.P := M.isProb
  have hp : M.prior = 1/2 := fairPrior _ _ _
  have hb := direct M rfl hp S (fun _ => rfl)
  have pref : value ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have hφ : InPhi S (fun _ _ => 0) := by
    refine ⟨fun _ => measurable_const, fun _ => continuous_const.lowerSemicontinuous, ?_⟩
    exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (μ := M.P) _)
  have hbound : (M.prior : EReal) ≤ endoWorst S value (fun _ _ => 0) := by
    refine le_iInf fun C => le_iInf fun H => le_iInf fun h => ?_
    have hbest := freeBest S (H := H) h.2.2.2
    rw [endoOutcome, if_pos ⟨_, _, hbest⟩]
    exact le_iInf fun F => le_iInf fun l => le_iInf fun hl =>
      EReal.coe_le_coe_iff.mpr (optimalPay S h.2.2.2 F l hl.1)
  have h := ((claim S ⟨0, 1, zero_lt_one, rfl⟩ _ hb).1 value pref).2 _ hφ
  have hbad := hbound.trans (h.trans (sandboxPay rfl S))
  rw [hp] at hbad
  exact (show ¬ (1/2 : ℝ) ≤ 0 by norm_num) (EReal.coe_le_coe_iff.mp (by simpa using hbad))

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (hL : ∃ a b : ℝ, a < b ∧ L.carrier = Set.Icc a b)
    (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar),
    (∀ u ∈ AgentPrefs M.v, InPhi S (sandbox ℓbar) ∧
      ∀ φ, InPhi S φ → endoWorst S u φ ≤ endoWorst S u (sandbox ℓbar)) ∧
    (InPhi S (sandbox ℓbar) ∧ ∀ φ, InPhi S φ → endoWorstD S φ ≤ endoWorstD S (sandbox ℓbar))) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0} P id measurable_id (Measure.map_id)
