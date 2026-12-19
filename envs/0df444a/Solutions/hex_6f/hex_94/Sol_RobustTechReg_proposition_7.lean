-- Prove2me | solution 1 for RobustTechReg.proposition_7
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:08:11.354619+00:00
-- url     : https://prove2.me/submissions/754c0173-6d6f-4ad4-a234-396cac4e49aa

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv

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

private def levels : TechSpace where
  carrier := {0, 1, 2, 3}
  isCompact := by exact (((Set.finite_singleton _).insert _).insert _).insert _ |>.isCompact
  nonempty := ⟨0, by simp⟩
  nonneg := by norm_num [Set.insert_subset_iff]
  discrete_or_continuous := Or.inl (by simp)

private def low : levels.Lvl := ⟨0, by simp [levels]⟩
private def bar : levels.Lvl := ⟨1, by simp [levels]⟩
private def extra : levels.Lvl := ⟨2, by simp [levels]⟩
private def last : levels.Lvl := ⟨3, by simp [levels]⟩

private lemma casesLvl (x : levels.Lvl) : x = low ∨ x = bar ∨ x = extra ∨ x = last := by
  rcases x.property with h | h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))

private lemma leLast (x : levels.Lvl) : x ≤ last := by
  change (x : ℝ) ≤ 3
  rcases casesLvl x with rfl|rfl|rfl|rfl <;> norm_num [low, bar, extra, last]

private instance : Finite levels.Lvl := (show levels.carrier.Finite by simp [levels]).to_subtype
private instance : DiscreteTopology levels.Lvl := Finite.instDiscreteTopology

private def value : StatePayoff := ⟨fun x => 5 * x, fun x => -2 * x ^ 2⟩

private lemma principal : IsPrincipalPayoff value := by
  refine ⟨fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by norm_num), ?_,
    (contDiff_const.mul contDiff_id).contDiffOn, (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn,
    by simp [value], by simp [value]⟩
  intro x hx y _ h
  exact mul_lt_mul_of_neg_left (pow_lt_pow_left₀ h (Set.mem_Ici.mp hx) (by decide : (2 : ℕ) ≠ 0))
    (by norm_num)

private lemma direct (M : Model Ω) (hv : M.v = value) (hp : M.prior = 1/2)
    (S : Setting M levels) (hG : ∀ x, S.G x = ⊥) :
    IsLBar S (fun _ => bar) ∧ UniquePrincipalOpt S := by
  have : IsProbabilityMeasure M.P := M.isProb
  obtain ⟨ω, _⟩ := (Eventually.of_forall (f := ae M.P) (fun _ => True.intro)).exists
  have pay (x : levels.Lvl) : payVal M S.G M.v (fun _ => x) = value.ind (1/2) x := by
    rw [atConstant M S.G _ _ x (Eventually.of_forall fun _ => rfl), hp, hv]
  have pb : IsPrincipalOpt S (fun _ => bar) := by
    refine ⟨isStoppingTime_const _ _, fun l hl => ?_⟩
    rw [blindStops S.G hG l hl ω, pay, pay]
    rcases casesLvl (l ω) with h|h|h|h <;> rw [h] <;>
      norm_num [StatePayoff.ind, value, low, bar, extra, last]
  have eq (l : Ω → levels.Lvl) (hl : IsPrincipalOpt S l) : l = fun _ => bar := by
    have h := hl.2 _ pb.1
    have e := blindStops S.G hG l hl.1 ω
    rw [e, pay, pay] at h
    rw [e]
    rcases casesLvl (l ω) with t|t|t|t <;> rw [t] at h ⊢ <;>
      norm_num [StatePayoff.ind, value, low, bar, extra, last] at h
  refine ⟨⟨pb, fun l hl => ?_⟩, fun l r hl hr => ?_⟩
  · rw [eq l hl]
    exact Eventually.of_forall fun _ => le_rfl
  · rw [eq l hl, eq r hr]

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

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (ℓbar : Ω → L.Lvl)
    (hℓbar : IsLBar S ℓbar),
    (∀ u ∈ AgentPrefs M.v, (∀ μ ∈ Set.Icc (0 : ℝ) 1, IsQuasiconcaveOn L.carrier (u.ind μ)) →
      SolvesUSR S {u} (sandbox ℓbar)) ∧
    SolvesUSR S {u | u ∈ AgentPrefs M.v ∧ ∀ μ ∈ Set.Icc (0 : ℝ) 1, IsQuasiconcaveOn L.carrier (u.ind μ)}
      (sandbox ℓbar)) := by
  intro claim
  let M := model P value principal
  let S := market P ξ hξ hlaw value principal levels
  have prob : IsProbabilityMeasure M.P := M.isProb
  have hp : M.prior = 1/2 := fairPrior _ _ _
  have hb := (direct M rfl hp S (fun _ => rfl)).1
  have qc (p : ℝ) (hp' : p ∈ Set.Icc (0 : ℝ) 1) :
      IsQuasiconcaveOn levels.carrier (value.ind p) := by
    intro x _ y _ z _ hxy hyz
    simp only [StatePayoff.ind, value]
    by_cases h : 0 ≤ 5*p - 2*(1-p)*(x+y)
    · exact min_le_of_left_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) h])
    · have t : 5*p - 2*(1-p)*(y+z) ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hp'.2) (sub_nonneg.mpr (hxy.trans hyz))]
      exact min_le_of_right_le (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyz) t])
  let φ : levels.Lvl → Bool × Ω → EReal := fun l _ => if l = last then 0 else ⊤
  have hφ : InPhi S φ := by
    refine ⟨fun _ => measurable_const, fun _ => continuous_of_discreteTopology.lowerSemicontinuous, ?_⟩
    have hz (l : levels.Lvl) (ω : Bool × Ω) : (φ l ω).toReal = 0 := by
      simp only [φ]; split <;> simp
    simp only [hz]
    exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (μ := M.P) _)
  have hbound : ((-3/2 : ℝ) : EReal) ≤ usrWorst S {value} φ := by
    refine le_iInf fun F => le_iInf₂ fun u _ => le_iInf₂ fun l (hl : IsUndominatedStop S F u φ l) => ?_
    have all : ∀ᵐ ω ∂M.P, l ω = last := by
      rw [ae_iff]
      refine measure_mono_null ?_ hl.2
      intro ω h
      change l ω ≠ last at h
      refine ⟨last, lt_of_le_of_ne (leLast _) h, ?_⟩
      simp [φ, h]
    change _ ≤ (payVal M F.F M.v l : EReal)
    rw [atConstant M F.F _ l last all, hp]
    change _ ≤ (value.ind (1/2) last : EReal)
    exact EReal.coe_le_coe_iff.mpr (by norm_num [value, last, StatePayoff.ind])
  let l : Bool × Ω → levels.Lvl := fun ω => if ω.1 then extra else last
  have hl (x : levels.Lvl) : MeasurableSet {ω | l ω ≤ x} := by
    let s := {b : Bool | (if b then extra else last) ≤ x}
    exact measurable_fst (Set.toFinite s).measurableSet
  have hu : IsUndominatedStop S (informed S) value (sandbox (fun _ => bar)) l := by
    refine ⟨fullStop S l hl, ?_⟩
    have he : ∀ ω, bar < l ω := by
      intro ω
      unfold l
      split
      · exact show (1 : ℝ) < 2 by norm_num
      · exact show (1 : ℝ) < 3 by norm_num
    have hn (ω : Bool × Ω) (s : levels.Lvl) (hs : l ω < s) :
        sandbox (fun _ => bar) s ω = ⊤ := if_neg ((he ω).trans hs).not_ge
    refine measure_mono_null ?_ (measure_empty (μ := M.P))
    rintro ω ⟨s, hs, hlt⟩
    rw [hn ω s hs, EReal.sub_top] at hlt
    exact (not_lt_bot hlt).elim
  have pay : payVal M (informed S).F M.v l = -4 := by
    rw [payVal, fullBelief S l hl]
    let f := fun b : Bool => value.ind (state b) ((if b then extra else last) : levels.Lvl)
    change (∫ p : Bool × Ω, f p.1 ∂coin.prod P) = _
    rw [fairIntegral]
    norm_num [f, state, value, StatePayoff.ind, extra, last]
  have idpref : value ∈ AgentPrefs M.v := ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩
  have h := ((claim S (fun _ => rfl) _ hb).1 value idpref qc).2 φ hφ
  have bad : ((-3/2 : ℝ) : EReal) ≤ (payVal M (informed S).F M.v l : EReal) := by
    refine hbound.trans (h.trans ?_)
    exact iInf_le_of_le (informed S) (iInf₂_le_of_le value (Set.mem_singleton _) (iInf₂_le _ hu))
  rw [pay, EReal.coe_le_coe_iff] at bad
  norm_num at bad

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (hS : NoPrincipalLearning S) (ℓbar : Ω → L.Lvl)
    (hℓbar : IsLBar S ℓbar),
    (∀ u ∈ AgentPrefs M.v, (∀ μ ∈ Set.Icc (0 : ℝ) 1, IsQuasiconcaveOn L.carrier (u.ind μ)) →
      SolvesUSR S {u} (sandbox ℓbar)) ∧
    SolvesUSR S {u | u ∈ AgentPrefs M.v ∧ ∀ μ ∈ Set.Icc (0 : ℝ) 1, IsQuasiconcaveOn L.carrier (u.ind μ)}
      (sandbox ℓbar)) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0} P id measurable_id (Measure.map_id)
