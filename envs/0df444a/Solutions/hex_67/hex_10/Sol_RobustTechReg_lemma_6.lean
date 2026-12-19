-- Prove2me | solution 1 for RobustTechReg.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:10:59.799726+00:00
-- url     : https://prove2.me/submissions/e14c1404-b4ca-4919-a02e-c2448f348f5d

import Definitions.hex_94.hex_ac.Def_RobustTechReg_SolvesOSP
import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}

lemma lvl_le_iff (a b : L.Lvl) : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := Iff.rfl
lemma lvl_lt_iff (a b : L.Lvl) : a < b ↔ (a : ℝ) < (b : ℝ) := Iff.rfl

lemma bddBelow_carrier (L : TechSpace) : BddBelow L.carrier := L.isCompact.bddBelow
lemma bddAbove_carrier (L : TechSpace) : BddAbove L.carrier := L.isCompact.bddAbove

lemma bot_le' (l : L.Lvl) : L.bot ≤ l := by
  rw [lvl_le_iff]; exact csInf_le (bddBelow_carrier L) l.2

lemma le_top' (l : L.Lvl) : (l : ℝ) ≤ L.top := le_csSup (bddAbove_carrier L) l.2

lemma top_mem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

/-- The largest level below a real number `r` (if there is one). -/
lemma exists_floor (L : TechSpace) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ ∀ l : L.Lvl, (l : ℝ) ≤ r → l ≤ i) ∨ (∀ l : L.Lvl, r < l) := by
  by_cases h : (L.carrier ∩ Set.Iic r).Nonempty
  · left
    have hc : IsCompact (L.carrier ∩ Set.Iic r) := L.isCompact.inter_right isClosed_Iic
    have hm := hc.sSup_mem h
    refine ⟨⟨_, hm.1⟩, hm.2, fun l hl => ?_⟩
    exact le_csSup hc.bddAbove ⟨l.2, hl⟩
  · right
    intro l
    by_contra hl
    exact h ⟨l, l.2, le_of_not_gt hl⟩

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

/-- `{ℓ ≤ r}` for a real `r ≥ j`-free bound: it lies in `F i` for the floor level `i` of `r`. -/
lemma stop_real_le (ℓ : Ω → L.Lvl) (r : ℝ) :
    (∃ i : L.Lvl, (i : ℝ) ≤ r ∧ {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓ ω ≤ i}) ∨
      {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} = ∅ := by
  rcases exists_floor L r with ⟨i, hi, hmax⟩ | hnone
  · left
    refine ⟨i, hi, ?_⟩
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hi⟩
  · right
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hnone _

lemma isStopLevel_iff {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} :
    IsStopLevel F ℓ ↔ ∀ i : L.Lvl, MeasurableSet[F i] {ω | ℓ ω ≤ i} := by
  unfold IsStopLevel IsStoppingTime
  simp only [WithTop.coe_le_coe]

lemma measurableSet_stop_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (i : L.Lvl) : MeasurableSet[F i] {ω | ℓ ω ≤ i} := isStopLevel_iff.1 hℓ i

/-- `{ℓ ≤ r}` is `F j`-measurable whenever `r ≤ j`. -/
lemma measurableSet_stop_real_le {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) (j : L.Lvl) (hrj : r ≤ j) : MeasurableSet[F j] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]
    exact F.mono (show i ≤ j from (lvl_le_iff _ _).2 (le_trans hi hrj)) _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact @MeasurableSet.empty _ (F j)

lemma measurableSet_stop_real_le' {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (r : ℝ) : MeasurableSet[m0] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} := by
  rcases stop_real_le ℓ r with ⟨i, hi, heq⟩ | heq
  · rw [heq]; exact F.le i _ (measurableSet_stop_le hℓ i)
  · rw [heq]; exact MeasurableSet.empty

lemma measurable_val_of_le {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : ∀ r : ℝ, MeasurableSet[m] {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r}) :
    Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  letI : MeasurableSpace Ω := m
  exact measurable_of_Iic h

lemma measurable_of_val {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl}
    (h : Measurable[m] (fun ω => ((ℓ ω : L.Lvl) : ℝ))) : Measurable[m] ℓ :=
  @Measurable.subtype_mk Ω ℝ m _ _ _ h (fun ω => (ℓ ω).2)

lemma measurable_stop {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable ℓ :=
  measurable_of_val (measurable_val_of_le (measurableSet_stop_real_le' hℓ))

lemma isStopLevel_const (F : Filtration L.Lvl m0) (i : L.Lvl) : IsStopLevel F (fun _ : Ω => i) :=
  isStoppingTime_const F i

lemma isStopLevel_max {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => max (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | max (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∩ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).inter (h₂ i)

lemma isStopLevel_min {F : Filtration L.Lvl m0} {ℓ₁ ℓ₂ : Ω → L.Lvl} (h₁ : IsStopLevel F ℓ₁)
    (h₂ : IsStopLevel F ℓ₂) : IsStopLevel F (fun ω => min (ℓ₁ ω) (ℓ₂ ω)) := by
  rw [isStopLevel_iff] at *
  intro i
  have : {ω | min (ℓ₁ ω) (ℓ₂ ω) ≤ i} = {ω | ℓ₁ ω ≤ i} ∪ {ω | ℓ₂ ω ≤ i} := by
    ext ω; simp
  rw [this]; exact (h₁ i).union (h₂ i)


/-! ### The stopped σ-algebra -/

lemma stopSigma_le (F : Filtration L.Lvl m0) (ℓ : Ω → L.Lvl) : stopSigma F ℓ ≤ m0 := by
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  exact (iSup_le F.le) s hs.1

lemma measurableSet_stopSigma_iff_aux {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (hℓ : IsStopLevel F ℓ) (hA : MeasurableSet[stopSigma F ℓ] A) :
    MeasurableSet[⨆ t, F t] A ∧ ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := by
  unfold stopSigma at hA
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC t ht _ => exact ht
  | empty => exact ⟨@MeasurableSet.empty _ (⨆ t, F t), fun i => by
      simp only [Set.empty_inter]; exact @MeasurableSet.empty _ (F i)⟩
  | compl t _ ih =>
    refine ⟨ih.1.compl, fun i => ?_⟩
    have : tᶜ ∩ {ω | ℓ ω ≤ i} = {ω | ℓ ω ≤ i} \ (t ∩ {ω | ℓ ω ≤ i}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]
    exact (measurableSet_stop_le hℓ i).diff (ih.2 i)
  | iUnion s _ ih =>
    refine ⟨MeasurableSet.iUnion fun n => (ih n).1, fun i => ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n => (ih n).2 i


lemma measurableSet_stopSigma_of {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} {A : Set Ω}
    (h1 : MeasurableSet[⨆ t, F t] A) (h2 : ∀ i : L.Lvl, MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i})) :
    MeasurableSet[stopSigma F ℓ] A :=
  MeasurableSpace.measurableSet_generateFrom ⟨h1, h2⟩

lemma measurableSet_stopSigma_inter {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {A : Set Ω} (hA : MeasurableSet[stopSigma F ℓ] A) (i : L.Lvl) :
    MeasurableSet[F i] (A ∩ {ω | ℓ ω ≤ i}) := (measurableSet_stopSigma_iff_aux hℓ hA).2 i

lemma le_iSup_F (F : Filtration L.Lvl m0) (i : L.Lvl) {A : Set Ω} (hA : MeasurableSet[F i] A) :
    MeasurableSet[⨆ t, F t] A := le_iSup (fun t => F t) i A hA

lemma measurable_stopSigma_val {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] (fun ω => ((ℓ ω : L.Lvl) : ℝ)) := by
  refine measurable_val_of_le fun r => measurableSet_stopSigma_of ?_ fun i => ?_
  · rcases stop_real_le ℓ r with ⟨j, _, heq⟩ | heq
    · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hℓ j)
    · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
  · have : {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ r} ∩ {ω | ℓ ω ≤ i} = {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ min r i} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff, lvl_le_iff]
    rw [this]
    exact measurableSet_stop_real_le hℓ _ i (min_le_right _ _)

lemma measurable_stopSigma {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ) :
    Measurable[stopSigma F ℓ] ℓ := measurable_of_val (measurable_stopSigma_val hℓ)

/-! ### Bounded continuous payoffs on the technology space -/

lemma compactSpace (L : TechSpace) : CompactSpace L.Lvl := isCompact_iff_compactSpace.mp L.isCompact

lemma exists_bound (f : L.Lvl → ℝ) (hf : Continuous f) : ∃ C, ∀ l, |f l| ≤ C := by
  haveI := compactSpace L
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun l => by simpa [Real.norm_eq_abs] using hC l (Set.mem_univ l)⟩

/-- A payoff `w` is continuous on the technology space. -/
def ContW (L : TechSpace) (w : StatePayoff) : Prop :=
  Continuous (fun l : L.Lvl => w.good l) ∧ Continuous (fun l : L.Lvl => w.bad l)

lemma contW_of_principal (L : TechSpace) {v : StatePayoff} (hv : IsPrincipalPayoff v) :
    ContW L v := by
  constructor
  · have h := hv.good_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)
  · have h := hv.bad_C1.continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp (h.mono L.nonneg)

lemma contW_comp (L : TechSpace) {v : StatePayoff} (hv : ContW L v) {g : ℝ → ℝ}
    (hg : Continuous g) : ContW L (v.comp g) :=
  ⟨hg.comp hv.1, hg.comp hv.2⟩

lemma continuous_of_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) : Continuous g := by
  have := hg.continuousOn isOpen_univ
  exact continuousOn_univ.mp this

lemma contW_of_prefs (L : TechSpace) {v u : StatePayoff} (hv : IsPrincipalPayoff v)
    (hu : u ∈ AgentPrefs v) : ContW L u := by
  obtain ⟨g, _, hgc, rfl⟩ := hu
  exact contW_comp L (contW_of_principal L hv) (continuous_of_convex hgc)

/-- The realized payoff `w(θ, ℓ)`. -/
noncomputable def rv (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : Ω → ℝ :=
  fun ω => w.ind (M.θ ω) (ℓ ω)

/-- `J(ℓ) = E[w(θ, ℓ)]`. -/
noncomputable def J (M : Model Ω) (w : StatePayoff) (ℓ : Ω → L.Lvl) : ℝ := ∫ ω, rv M w ℓ ω ∂M.P

lemma θ_abs_le (M : Model Ω) (ω : Ω) : |M.θ ω| ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_nonneg (M : Model Ω) (ω : Ω) : 0 ≤ M.θ ω := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma θ_le_one (M : Model Ω) (ω : Ω) : M.θ ω ≤ 1 := by
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma ind_eq (w : StatePayoff) (μ l : ℝ) : w.ind μ l = w.bad l + μ * (w.good l - w.bad l) := by
  unfold StatePayoff.ind; ring


lemma measurable_comp_lvl {m : MeasurableSpace Ω} {ℓ : Ω → L.Lvl} (hℓ : Measurable[m] ℓ)
    {f : L.Lvl → ℝ} (hf : Continuous f) : Measurable[m] (fun ω => f (ℓ ω)) :=
  hf.measurable.comp hℓ

lemma abs_ind_le (w : StatePayoff) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (l : ℝ) {Ca Cb : ℝ}
    (ha : |w.good l| ≤ Ca) (hb : |w.bad l| ≤ Cb) : |w.ind μ l| ≤ Ca + Cb := by
  unfold StatePayoff.ind
  have e1 : |μ * w.good l| ≤ |w.good l| := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  have e2 : |(1 - μ) * w.bad l| ≤ |w.bad l| := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - μ)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  linarith [abs_add_le (μ * w.good l) ((1 - μ) * w.bad l)]

lemma measurable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Measurable (rv M w ℓ) := by
  unfold rv StatePayoff.ind
  have ha := measurable_comp_lvl hℓ hw.1
  have hb := measurable_comp_lvl hℓ hw.2
  exact (M.θ_meas.mul ha).add ((measurable_const.sub M.θ_meas).mul hb)

lemma rv_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ (ℓ : Ω → L.Lvl) ω, |rv M w ℓ ω| ≤ C := by
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  exact ⟨Ca + Cb, fun ℓ ω => abs_ind_le w (θ_nonneg M ω) (θ_le_one M ω) _ (hCa _) (hCb _)⟩

lemma integrable_rv (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable ℓ) : Integrable (rv M w ℓ) M.P := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  exact Integrable.of_bound (measurable_rv M hw hℓ).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ℓ ω)

/-- **Tower property**: `E[W(µ_ℓ, ℓ)] = E[w(θ, ℓ)]` for every stopping level `ℓ`. -/
lemma payVal_eq (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    {w : StatePayoff} (hw : ContW L w) : payVal M F w ℓ = J M w ℓ := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := measurable_stopSigma hℓ
  have ham : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable[stopSigma F ℓ] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hdm : Measurable[stopSigma F ℓ] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) M.P :=
    integrable_condExp.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F ℓ) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h.symm)
  have e1 : payVal M F w ℓ = ∫ ω, (w.bad (ℓ ω) +
      (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | stopSigma F ℓ] ω) ∂M.P := by
    unfold payVal belief
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdc, integral_add hb hdθ, key]


/-! ### Extended-real expectations -/

lemma eExp_congr_ae (P : Measure Ω) {X Y : Ω → EReal} (h : X =ᵐ[P] Y) : eExp P X = eExp P Y := by
  unfold eExp
  have h1 : ∫⁻ ω, (-X ω).toENNReal ∂P = ∫⁻ ω, (-Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  have h2 : ∫⁻ ω, (X ω).toENNReal ∂P = ∫⁻ ω, (Y ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  rw [h1, h2]

lemma eExp_coe (P : Measure Ω) {f : Ω → ℝ} (hf : Integrable f P) :
    eExp P (fun ω => ((f ω : ℝ) : EReal)) = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  unfold eExp
  have hneg : ∀ ω, (-((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (-f ω) := fun ω => by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hpos : ∀ ω, (((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (f ω) := fun ω =>
    EReal.real_coe_toENNReal _
  simp_rw [hneg, hpos]
  have h1 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  have h2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤ := hf.lintegral_lt_top.ne
  rw [if_neg h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

lemma eExp_eq_bot (P : Measure Ω) {X : Ω → EReal} {B : Set Ω} (hB : MeasurableSet B)
    (hpos : P B ≠ 0) (hX : ∀ ω ∈ B, X ω = ⊥) : eExp P X = ⊥ := by
  unfold eExp
  have : ∫⁻ ω, (-X ω).toENNReal ∂P = ⊤ := by
    refine top_le_iff.mp ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * P B := (ENNReal.top_mul hpos).symm
      _ = ∫⁻ ω, B.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂P := (lintegral_indicator_const hB _).symm
      _ ≤ ∫⁻ ω, (-X ω).toENNReal ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω, hX ω hω]; simp
        · rw [Set.indicator_of_notMem hω]; exact zero_le
  rw [if_pos this]

variable {M : Model Ω}

lemma integrable_ind_belief (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F ℓ) {w : StatePayoff} (hw : ContW L w) :
    Integrable (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) M.P := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := (measurable_stopSigma hℓ).mono hm le_rfl
  have ham : Measurable (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hlm hw.1
  have hbm : Measurable (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hlm hw.2
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    hbm.aestronglyMeasurable Cb (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω) M.P :=
    integrable_condExp.bdd_mul (ham.sub hbm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _)))
  have : (fun ω => w.ind (belief M F ℓ ω) (ℓ ω)) =
      fun ω => w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * belief M F ℓ ω := by
    ext ω; rw [ind_eq]; ring
  rw [this]; exact hb.add hdc

lemma sandbox_apply (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) :
    sandbox ℓbar s ω = if s ≤ ℓbar ω then 0 else ⊤ := rfl

open Classical in
/-- The agent's objective under the sandbox: `E[u(θ, ℓ)]` if `ℓ ≤ ℓ̄` a.s., and `−∞` otherwise. -/
lemma agentObj_sandbox {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : ContW L u)
    {ℓbar : Ω → L.Lvl} (hℓbar : Measurable ℓbar) {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F.F ℓ) :
    agentObj S F u (sandbox ℓbar) ℓ =
      if ∀ᵐ ω ∂M.P, ℓ ω ≤ ℓbar ω then ((J M u ℓ : ℝ) : EReal) else ⊥ := by
  unfold agentObj
  split_ifs with h
  · rw [eExp_congr_ae M.P (Y := fun ω => ((u.ind (belief M F.F ℓ ω) (ℓ ω) : ℝ) : EReal))]
    · rw [eExp_coe M.P (integrable_ind_belief M hℓ hu), ← payVal, payVal_eq M hℓ hu]
    · filter_upwards [h] with ω hω
      rw [sandbox_apply, if_pos hω, sub_zero]
  · have hB : MeasurableSet {ω | ℓbar ω < ℓ ω} :=
      measurableSet_lt hℓbar (measurable_stop hℓ)
    refine eExp_eq_bot M.P hB ?_ fun ω hω => ?_
    · intro h0
      apply h
      have : ∀ᵐ ω ∂M.P, ω ∉ {ω | ℓbar ω < ℓ ω} := measure_eq_zero_iff_ae_notMem.mp h0
      filter_upwards [this] with ω hω
      simpa [not_lt] using hω
    · rw [sandbox_apply, if_neg (not_le.mpr hω)]
      simp


/-! ### Countable suprema and infima of stopping levels -/

lemma bddAbove_range_lvl (f : ℕ → L.Lvl) : BddAbove (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddAbove_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma bddBelow_range_lvl (f : ℕ → L.Lvl) : BddBelow (Set.range fun n => (f n : ℝ)) := by
  obtain ⟨b, hb⟩ := bddBelow_carrier L
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (f n).2⟩

lemma iSup_mem_L (f : ℕ → L.Lvl) : (⨆ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csSup_mem_closure (Set.range_nonempty _) (bddAbove_range_lvl f))

lemma iInf_mem_L (f : ℕ → L.Lvl) : (⨅ n, (f n : ℝ)) ∈ L.carrier := by
  have hsub : Set.range (fun n => (f n : ℝ)) ⊆ L.carrier := by rintro _ ⟨n, rfl⟩; exact (f n).2
  exact L.isCompact.isClosed.closure_subset_iff.mpr hsub
    (csInf_mem_closure (Set.range_nonempty _) (bddBelow_range_lvl f))

/-- Pointwise supremum of countably many levels. -/
noncomputable def lsup (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨆ n, ((ℓs n ω : L.Lvl) : ℝ), iSup_mem_L (fun n => ℓs n ω)⟩

/-- Pointwise infimum of countably many levels. -/
noncomputable def linf (ℓs : ℕ → Ω → L.Lvl) : Ω → L.Lvl :=
  fun ω => ⟨⨅ n, ((ℓs n ω : L.Lvl) : ℝ), iInf_mem_L (fun n => ℓs n ω)⟩

lemma lsup_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((lsup ℓs ω : L.Lvl) : ℝ) = ⨆ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma linf_val (ℓs : ℕ → Ω → L.Lvl) (ω : Ω) :
    ((linf ℓs ω : L.Lvl) : ℝ) = ⨅ n, ((ℓs n ω : L.Lvl) : ℝ) := rfl

lemma le_lsup (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : ℓs n ω ≤ lsup ℓs ω := by
  rw [lvl_le_iff, lsup_val]
  exact le_ciSup (bddAbove_range_lvl (fun n => ℓs n ω)) n

lemma linf_le (ℓs : ℕ → Ω → L.Lvl) (n : ℕ) (ω : Ω) : linf ℓs ω ≤ ℓs n ω := by
  rw [lvl_le_iff, linf_val]
  exact ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n

lemma isStopLevel_lsup {F : Filtration L.Lvl m0} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (lsup ℓs) := by
  rw [isStopLevel_iff]
  intro i
  have : {ω | lsup ℓs ω ≤ i} = ⋂ n, {ω | ℓs n ω ≤ i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, lvl_le_iff, lsup_val]
    exact ciSup_le_iff (bddAbove_range_lvl (fun n => ℓs n ω))
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_stop_le (h n) i

lemma isStopLevel_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, IsStopLevel F (ℓs n)) : IsStopLevel F (linf ℓs) := by
  rw [isStopLevel_iff]
  intro t
  refine hrc t _ ?_
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  have hset : {ω | linf ℓs ω ≤ t} =
      ⋂ k : ℕ, ⋃ n : ℕ, {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, lvl_le_iff, linf_val]
    constructor
    · intro hω k
      have hpos : (0 : ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
      obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt hω (lt_add_of_pos_right _ hpos))
      exact ⟨n, hn.le⟩
    · intro hω
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨n, hn⟩ := hω k
      have h1 : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
      have h2 := ciInf_le (bddBelow_range_lvl (fun n => ℓs n ω)) n
      linarith
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => ?_
  set r : ℝ := (t : ℝ) + 1 / ((k + K : ℕ) + 1 : ℝ) with hr
  have htr : (t : ℝ) ≤ r := by
    have : (0:ℝ) < 1 / ((k + K : ℕ) + 1 : ℝ) := by positivity
    linarith
  have hrε : r < (t : ℝ) + ε := by
    rw [hr]
    have : (1 : ℝ) / ((k + K : ℕ) + 1 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    linarith
  rcases exists_floor L r with ⟨i, hir, hmax⟩ | hnone
  · have heq : {ω | ((ℓs n ω : L.Lvl) : ℝ) ≤ r} = {ω | ℓs n ω ≤ i} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => hmax _ h, fun h => le_trans ((lvl_le_iff _ _).1 h) hir⟩
    rw [heq]
    have hti : t ≤ i := hmax t htr
    exact le_iSup₂ (f := fun l' (_ : t ≤ l' ∧ (l' : ℝ) < (t : ℝ) + ε) => F l') i
      ⟨hti, lt_of_le_of_lt hir hrε⟩ _ (measurableSet_stop_le (h n) i)
  · exact absurd (hnone t) (not_lt.mpr htr)

/-! ### Continuity of `J` along converging stopping levels -/

lemma J_tendsto (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓs : ℕ → Ω → L.Lvl}
    {ℓ : Ω → L.Lvl} (hmeas : ∀ n, Measurable (ℓs n))
    (hlim : ∀ ω, Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (ℓ ω : ℝ))) :
    Tendsto (fun n => J M w (ℓs n)) atTop (𝓝 (J M w ℓ)) := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  unfold J
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (measurable_rv M hw (hmeas n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ ω) (ae_of_all _ fun ω => ?_)
  have h1 : Tendsto (fun n => ℓs n ω) atTop (𝓝 (ℓ ω)) := tendsto_subtype_rng.mpr (hlim ω)
  unfold rv StatePayoff.ind
  have ha := (hw.1.tendsto (ℓ ω)).comp h1
  have hb := (hw.2.tendsto (ℓ ω)).comp h1
  exact (tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hb)

lemma tendsto_lsup_of_monotone {ℓs : ℕ → Ω → L.Lvl} (hmono : ∀ ω, Monotone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (lsup ℓs ω : ℝ)) := by
  rw [lsup_val]
  exact tendsto_atTop_ciSup (fun a b hab => (hmono ω hab)) (bddAbove_range_lvl _)

lemma tendsto_linf_of_antitone {ℓs : ℕ → Ω → L.Lvl} (hanti : ∀ ω, Antitone fun n => ℓs n ω) (ω : Ω) :
    Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (linf ℓs ω : ℝ)) := by
  rw [linf_val]
  exact tendsto_atTop_ciInf (fun a b hab => (hanti ω hab)) (bddBelow_range_lvl _)


/-! ### Existence of a (largest) optimal stopping level -/

/-- Feasible stopping levels: `F`-stopping levels below `τ` almost surely. -/
def Feas (M : Model Ω) (F : Filtration L.Lvl m0) (τ ℓ : Ω → L.Lvl) : Prop :=
  IsStopLevel F ℓ ∧ ∀ᵐ ω ∂M.P, ℓ ω ≤ τ ω

lemma feas_max {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => max (a ω) (b ω)) :=
  ⟨isStopLevel_max ha.1 hb.1, by filter_upwards [ha.2, hb.2] with ω h1 h2; exact max_le h1 h2⟩

lemma feas_min {F : Filtration L.Lvl m0} {τ a b : Ω → L.Lvl} (ha : Feas M F τ a) (hb : Feas M F τ b) :
    Feas M F τ (fun ω => min (a ω) (b ω)) :=
  ⟨isStopLevel_min ha.1 hb.1, by filter_upwards [ha.2] with ω h1; exact le_trans (min_le_left _ _) h1⟩

lemma feas_lsup {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (lsup ℓs) := by
  refine ⟨isStopLevel_lsup fun n => (h n).1, ?_⟩
  have : ∀ᵐ ω ∂M.P, ∀ n, ℓs n ω ≤ τ ω := ae_all_iff.mpr fun n => (h n).2
  filter_upwards [this] with ω hω
  rw [lvl_le_iff, lsup_val]
  exact ciSup_le fun n => hω n

lemma feas_linf {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F) {τ : Ω → L.Lvl}
    {ℓs : ℕ → Ω → L.Lvl} (h : ∀ n, Feas M F τ (ℓs n)) : Feas M F τ (linf ℓs) := by
  refine ⟨isStopLevel_linf hrc fun n => (h n).1, ?_⟩
  filter_upwards [(h 0).2] with ω hω
  exact le_trans (linf_le ℓs 0 ω) hω

lemma rv_max_min (M : Model Ω) (w : StatePayoff) (a b : Ω → L.Lvl) (ω : Ω) :
    rv M w (fun ω => max (a ω) (b ω)) ω + rv M w (fun ω => min (a ω) (b ω)) ω =
      rv M w a ω + rv M w b ω := by
  unfold rv
  rcases le_total (a ω) (b ω) with h | h
  · simp only [max_eq_right h, min_eq_left h]; ring
  · simp only [max_eq_left h, min_eq_right h]

lemma J_max_min (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {a b : Ω → L.Lvl}
    (ha : Measurable a) (hb : Measurable b) :
    J M w (fun ω => max (a ω) (b ω)) + J M w (fun ω => min (a ω) (b ω)) = J M w a + J M w b := by
  unfold J
  rw [← integral_add (integrable_rv M hw (ha.max hb)) (integrable_rv M hw (ha.min hb)),
    ← integral_add (integrable_rv M hw ha) (integrable_rv M hw hb)]
  congr 1; ext ω; exact rv_max_min M w a b ω

lemma J_le_bound (M : Model Ω) {w : StatePayoff} (hw : ContW L w) :
    ∃ C, ∀ ℓ : Ω → L.Lvl, Measurable ℓ → J M w ℓ ≤ C := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  refine ⟨C, fun ℓ hℓ => ?_⟩
  unfold J
  calc ∫ ω, rv M w ℓ ω ∂M.P ≤ ∫ _ω, C ∂M.P :=
        integral_mono (integrable_rv M hw hℓ) (integrable_const C) fun ω => (abs_le.mp (hC ℓ ω)).2
    _ = C := by simp

/-- Running maximum `max (ℓs m, …, ℓs (m+n))`. -/
noncomputable def rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) : ℕ → Ω → L.Lvl
  | 0 => ℓs m
  | n + 1 => fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω)

lemma rmax_succ (ℓs : ℕ → Ω → L.Lvl) (m n : ℕ) (ω : Ω) :
    rmax ℓs m (n + 1) ω = max (rmax ℓs m n ω) (ℓs (m + n + 1) ω) := rfl

lemma rmax_mono (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) : Monotone fun n => rmax ℓs m n ω :=
  monotone_nat_of_le_succ fun n => by rw [rmax_succ]; exact le_max_left _ _

lemma le_rmax (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) :
    ∀ n k, k ≤ n → ℓs (m + k) ω ≤ rmax ℓs m n ω := by
  intro n
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact le_rfl
  | succ n ih =>
    intro k hk
    rw [rmax_succ]
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact le_trans (ih k (Nat.lt_succ_iff.mp h)) (le_max_left _ _)
    · have : k = n + 1 := le_antisymm hk h
      subst this
      exact le_max_right _ _

lemma rmax_le (ℓs : ℕ → Ω → L.Lvl) (m : ℕ) (ω : Ω) (x : L.Lvl) :
    ∀ n, (∀ k, k ≤ n → ℓs (m + k) ω ≤ x) → rmax ℓs m n ω ≤ x := by
  intro n
  induction n with
  | zero =>
    intro h
    have := h 0 le_rfl
    rw [Nat.add_zero] at this
    exact this
  | succ n ih =>
    intro h
    rw [rmax_succ]
    exact max_le (ih fun k hk => h k (Nat.le_succ_of_le hk)) (h (n + 1) le_rfl)

lemma rmax_feas {F : Filtration L.Lvl m0} {τ : Ω → L.Lvl} {ℓs : ℕ → Ω → L.Lvl}
    (h : ∀ n, Feas M F τ (ℓs n)) (m : ℕ) : ∀ n, Feas M F τ (rmax ℓs m n) := by
  intro n
  induction n with
  | zero => exact h m
  | succ n ih => exact feas_max ih (h _)

theorem exists_opt (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ℓ, Feas M F τ ℓ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ℓ := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := J_le_bound M hw
  set Vs : Set ℝ := {x | ∃ ℓ, Feas M F τ ℓ ∧ J M w ℓ = x} with hVs
  have hbot : Feas M F τ (fun _ => L.bot) :=
    ⟨isStopLevel_const F L.bot, ae_of_all _ fun ω => bot_le' _⟩
  have hne : Vs.Nonempty := ⟨_, _, hbot, rfl⟩
  have hbdd : BddAbove Vs := ⟨C, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hC ℓ (measurable_stop hℓ.1)⟩
  set V := sSup Vs with hV
  have hle : ∀ ℓ, Feas M F τ ℓ → J M w ℓ ≤ V := fun ℓ hℓ => le_csSup hbdd ⟨ℓ, hℓ, rfl⟩
  have happrox : ∀ n : ℕ, ∃ ℓ, Feas M F τ ℓ ∧ V - (1/2:ℝ)^n < J M w ℓ := by
    intro n
    have hp := pow_pos (by norm_num : (0:ℝ) < 1/2) n
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show V - (1/2:ℝ)^n < V by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ℓs hℓsF hℓsJ using happrox
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  have hmax : ∀ a b, Feas M F τ a → Feas M F τ b →
      J M w a + J M w b - V ≤ J M w (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    have h1 := J_max_min M hw (hmeas ha) (hmeas hb)
    have h2 := hle _ (feas_min ha hb)
    linarith
  have hR : ∀ m n, V - (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) ≤ J M w (rmax ℓs m n) := by
    intro m n
    induction n with
    | zero =>
      have := hℓsJ m
      show _ ≤ J M w (ℓs m)
      simp only [pow_zero]; linarith
    | succ n ih =>
      have h1 := hmax _ _ (rmax_feas hℓsF m n) (hℓsF (m + n + 1))
      have h2 := hℓsJ (m + n + 1)
      have e : (1/2:ℝ)^m * (2 - (1/2:ℝ)^(n+1)) =
          (1/2:ℝ)^m * (2 - (1/2:ℝ)^n) + (1/2:ℝ)^(m+n+1) := by
        rw [pow_add, pow_add, pow_succ]; ring
      show _ ≤ J M w (fun ω => max (rmax ℓs m n ω) (ℓs (m + n + 1) ω))
      rw [e]; linarith
  set σ : ℕ → Ω → L.Lvl := fun m => lsup (rmax ℓs m) with hσ
  have hσF : ∀ m, Feas M F τ (σ m) := fun m => feas_lsup (rmax_feas hℓsF m)
  have hσJ : ∀ m, V - 2 * (1/2:ℝ)^m ≤ J M w (σ m) := by
    intro m
    have ht := J_tendsto M hw (fun n => hmeas (rmax_feas hℓsF m n))
      (tendsto_lsup_of_monotone (rmax_mono ℓs m))
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have h1 := hR m n
    have h2 : 0 ≤ (1/2:ℝ)^m * (1/2:ℝ)^n := by positivity
    linarith
  have hσanti : ∀ ω, Antitone fun m => σ m ω := by
    intro ω
    refine antitone_nat_of_succ_le fun m => ?_
    show lsup (rmax ℓs (m+1)) ω ≤ lsup (rmax ℓs m) ω
    rw [lvl_le_iff, lsup_val]
    refine ciSup_le fun n => ?_
    refine (lvl_le_iff _ _).1 (rmax_le ℓs (m+1) ω (lsup (rmax ℓs m) ω) n fun k _ => ?_)
    have h1 := le_rmax ℓs m ω (k+1) (k+1) le_rfl
    rw [show m + 1 + k = m + (k+1) by ring]
    exact le_trans h1 (le_lsup _ (k+1) ω)
  refine ⟨linf σ, feas_linf hrc hσF, fun ℓ' hℓ' => le_trans (hle ℓ' hℓ') ?_⟩
  have ht := J_tendsto M hw (fun m => hmeas (hσF m)) (tendsto_linf_of_antitone hσanti)
  have hlim : Tendsto (fun m : ℕ => V - 2 * (1/2:ℝ)^m) atTop (𝓝 V) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
    simpa using tendsto_const_nhds.sub this
  exact le_of_tendsto_of_tendsto' hlim ht hσJ


lemma integrable_val (M : Model Ω) {ℓ : Ω → L.Lvl} (hℓ : Measurable ℓ) :
    Integrable (fun ω => ((ℓ ω : L.Lvl) : ℝ)) M.P := by
  haveI := M.isProb
  refine Integrable.of_bound (measurable_subtype_coe.comp hℓ).aestronglyMeasurable
    (|L.top| + |((L.bot : L.Lvl) : ℝ)|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := bot_le' (ℓ ω)
  have h2 := le_top' (ℓ ω)
  rw [lvl_le_iff] at h1
  constructor
  · linarith [neg_abs_le ((L.bot : L.Lvl) : ℝ), abs_nonneg L.top]
  · linarith [le_abs_self L.top, abs_nonneg ((L.bot : L.Lvl) : ℝ)]

theorem exists_largest (M : Model Ω) {F : Filtration L.Lvl m0} (hrc : IsRightContinuous F)
    {τ : Ω → L.Lvl} {w : StatePayoff} (hw : ContW L w) :
    ∃ ρ, (Feas M F τ ρ ∧ ∀ ℓ', Feas M F τ ℓ' → J M w ℓ' ≤ J M w ρ) ∧
      ∀ ℓ', (Feas M F τ ℓ' ∧ ∀ ℓ'', Feas M F τ ℓ'' → J M w ℓ'' ≤ J M w ℓ') →
        ∀ᵐ ω ∂M.P, ℓ' ω ≤ ρ ω := by
  haveI := M.isProb
  obtain ⟨ℓ0, hℓ0F, hℓ0⟩ := exists_opt M hrc (τ := τ) hw
  set V := J M w ℓ0 with hV
  have hmeas : ∀ {ℓ}, Feas M F τ ℓ → Measurable ℓ := fun h => measurable_stop h.1
  let Opt : (Ω → L.Lvl) → Prop := fun ℓ => Feas M F τ ℓ ∧ V ≤ J M w ℓ
  have hOptmax : ∀ a b, Opt a → Opt b → Opt (fun ω => max (a ω) (b ω)) := by
    intro a b ha hb
    refine ⟨feas_max ha.1 hb.1, ?_⟩
    have h1 := J_max_min M hw (hmeas ha.1) (hmeas hb.1)
    have h2 := hℓ0 _ (feas_min ha.1 hb.1)
    linarith [ha.2, hb.2]
  let E : (Ω → L.Lvl) → ℝ := fun ℓ => ∫ ω, ((ℓ ω : L.Lvl) : ℝ) ∂M.P
  have hEle : ∀ ℓ : Ω → L.Lvl, Measurable ℓ → E ℓ ≤ L.top := by
    intro ℓ hℓ
    calc E ℓ ≤ ∫ _ω, L.top ∂M.P :=
          integral_mono (integrable_val M hℓ) (integrable_const _) fun ω => le_top' (ℓ ω)
      _ = L.top := by simp
  have hEmono : ∀ a b : Ω → L.Lvl, Measurable a → Measurable b → (∀ ω, a ω ≤ b ω) → E a ≤ E b :=
    fun a b ha hb hab => integral_mono (integrable_val M ha) (integrable_val M hb) fun ω => hab ω
  set Es : Set ℝ := {x | ∃ ℓ, Opt ℓ ∧ E ℓ = x} with hEs
  have hEne : Es.Nonempty := ⟨_, ℓ0, ⟨hℓ0F, le_rfl⟩, rfl⟩
  have hEbdd : BddAbove Es := ⟨L.top, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hEle ℓ (hmeas hℓ.1)⟩
  set s := sSup Es with hs
  have happ : ∀ n : ℕ, ∃ ℓ, Opt ℓ ∧ s - 1 / ((n : ℝ) + 1) < E ℓ := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hEne (show s - 1 / ((n:ℝ) + 1) < s by linarith)
    exact ⟨ℓ, hℓ, hlt⟩
  choose ρs hρsO hρsE using happ
  have hRO : ∀ n, Opt (rmax ρs 0 n) := by
    intro n
    induction n with
    | zero => exact hρsO 0
    | succ n ih => exact hOptmax _ _ ih (hρsO _)
  have hρF : Feas M F τ (lsup (rmax ρs 0)) := feas_lsup fun n => (hRO n).1
  have hρJ : V ≤ J M w (lsup (rmax ρs 0)) :=
    ge_of_tendsto (J_tendsto M hw (fun n => hmeas (hRO n).1) (tendsto_lsup_of_monotone (rmax_mono ρs 0)))
      (Eventually.of_forall fun n => (hRO n).2)
  have hρE : s ≤ E (lsup (rmax ρs 0)) := by
    have hlim : Tendsto (fun n : ℕ => E (lsup (rmax ρs 0)) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (E (lsup (rmax ρs 0)))) := by
      have := (tendsto_const_nhds (x := E (lsup (rmax ρs 0)))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 : E (ρs n) ≤ E (rmax ρs 0 n) := hEmono _ _ (hmeas (hρsO n).1) (hmeas (hRO n).1)
      fun ω => by have := le_rmax ρs 0 ω n n le_rfl; rwa [Nat.zero_add] at this
    have h2 : E (rmax ρs 0 n) ≤ E (lsup (rmax ρs 0)) := hEmono _ _ (hmeas (hRO n).1)
      (hmeas hρF) fun ω => le_lsup _ n ω
    have h3 := hρsE n
    linarith
  refine ⟨lsup (rmax ρs 0), ⟨hρF, fun ℓ' hℓ' => le_trans (hℓ0 ℓ' hℓ') hρJ⟩, ?_⟩
  rintro ℓ' ⟨hF', hopt'⟩
  set ρ := lsup (rmax ρs 0) with hρ
  have hO' : Opt ℓ' := ⟨hF', hopt' ℓ0 hℓ0F⟩
  have hOm : Opt (fun ω => max (ℓ' ω) (ρ ω)) := hOptmax _ _ hO' ⟨hρF, hρJ⟩
  have hEm : E (fun ω => max (ℓ' ω) (ρ ω)) ≤ E ρ := le_trans (le_csSup hEbdd ⟨_, hOm, rfl⟩) hρE
  have hmm : Measurable (fun ω => max (ℓ' ω) (ρ ω)) := (hmeas hF').max (hmeas hρF)
  have hnn : 0 ≤ᵐ[M.P] fun ω => ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ) :=
    ae_of_all _ fun ω => sub_nonneg.mpr ((lvl_le_iff _ _).1 (le_max_right _ _))
  have hint := (integrable_val M hmm).sub (integrable_val M (hmeas hρF))
  have hzero : ∫ ω, (((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) - ((ρ ω : L.Lvl) : ℝ)) ∂M.P = 0 := by
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))]
    have := integral_nonneg_of_ae hnn
    rw [integral_sub (integrable_val M hmm) (integrable_val M (hmeas hρF))] at this
    exact le_antisymm (by linarith) this
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  filter_upwards [hae] with ω hω
  have : ((max (ℓ' ω) (ρ ω) : L.Lvl) : ℝ) = ((ρ ω : L.Lvl) : ℝ) := by
    simpa [sub_eq_zero] using hω
  have h2 : max (ℓ' ω) (ρ ω) = ρ ω := Subtype.ext this
  rw [← h2]; exact le_max_left _ _


/-! ### Convexity: continuation incentives under `v` transfer to `u = g ∘ v` -/

/-- The right derivative of `g`. -/
noncomputable def rd (g : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin g (Set.Ioi x) x

lemma rd_mono {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) : Monotone (rd g) := by
  intro x y hxy
  have := hgc.monotoneOn_rightDeriv (by simp : x ∈ interior Set.univ) (by simp) hxy
  exact this

lemma rd_le_slope {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    rd g x * (y - x) ≤ g y - g x := by
  have h := hgc.rightDeriv_le_slope_of_mem_interior (by simp : x ∈ interior Set.univ)
    (Set.mem_univ y) hxy
  rw [slope_def_field] at h
  unfold rd
  rwa [le_div_iff₀ (sub_pos.mpr hxy)] at h

lemma slope_le_rd {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x y : ℝ} (hxy : x < y) :
    g y - g x ≤ rd g y * (y - x) := by
  have h := hgc.slope_le_leftDeriv_of_mem_interior (Set.mem_univ x)
    (by simp : y ∈ interior Set.univ) hxy
  have h2 := hgc.leftDeriv_le_rightDeriv_of_mem_interior (by simp : y ∈ interior Set.univ)
  rw [slope_def_field] at h
  unfold rd
  rw [div_le_iff₀ (sub_pos.mpr hxy)] at h
  nlinarith [sub_pos.mpr hxy]

lemma rd_nonneg {g : ℝ → ℝ} (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) (x : ℝ) :
    0 ≤ rd g x := by
  have h := slope_le_rd hgc (show x - 1 < x by linarith)
  have : g (x - 1) < g x := hg (by linarith)
  nlinarith

/-- The pointwise convexity bound behind Lemma 2: continuing from `m` to `p ≥ m` changes
`g ∘ v` by at least `g'₊(v(1,m))` times the change in `v`, in both states. -/
lemma convex_gain {g : ℝ → ℝ} (hgc : ConvexOn ℝ Set.univ g) {x1 y1 x0 y0 : ℝ}
    (h1 : x1 ≤ y1) (h0 : y0 ≤ x0) (h01 : x0 ≤ x1) :
    rd g x1 * (y1 - x1) ≤ g y1 - g x1 ∧ rd g x1 * (y0 - x0) ≤ g y0 - g x0 := by
  constructor
  · rcases eq_or_lt_of_le h1 with h | h
    · rw [h]; simp
    · exact rd_le_slope hgc h
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [h]; simp
    · have e1 := slope_le_rd hgc h
      have e2 := rd_mono hgc h01
      have : 0 ≤ x0 - y0 := by linarith
      nlinarith


lemma v_facts {v : StatePayoff} (hv : IsPrincipalPayoff v) {m p : L.Lvl} (hmp : m ≤ p) :
    v.good m ≤ v.good p ∧ v.bad p ≤ v.bad m ∧ v.bad m ≤ v.good m := by
  have hm0 : (0 : ℝ) ≤ m := L.nonneg m.2
  have hp0 : (0 : ℝ) ≤ p := L.nonneg p.2
  refine ⟨hv.good_strictMono.monotoneOn hm0 hp0 hmp, hv.bad_strictAnti.antitoneOn hm0 hp0 hmp, ?_⟩
  have h1 : v.good 0 ≤ v.good m := hv.good_strictMono.monotoneOn (le_refl (0:ℝ)) hm0 hm0
  have h2 : v.bad m ≤ v.bad 0 := hv.bad_strictAnti.antitoneOn (le_refl (0:ℝ)) hm0 hm0
  rw [hv.good_zero] at h1; rw [hv.bad_zero] at h2
  linarith

lemma gain_pt {v : StatePayoff} (hv : IsPrincipalPayoff v) {g : ℝ → ℝ}
    (hgc : ConvexOn ℝ Set.univ g) {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) {m p : L.Lvl} (hmp : m ≤ p) :
    rd g (v.good m) * (v.ind θ p - v.ind θ m) ≤ (v.comp g).ind θ p - (v.comp g).ind θ m := by
  obtain ⟨h1, h0, h01⟩ := v_facts hv hmp
  obtain ⟨e1, e0⟩ := convex_gain hgc h1 h0 h01
  rcases hθ with rfl | rfl
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith
  · simp only [StatePayoff.ind, StatePayoff.comp, Function.comp]; linarith

lemma ereal_coe_le_bot {x : ℝ} : ¬ ((x : EReal) ≤ ⊥) := by
  intro h; exact EReal.coe_ne_bot x (le_bot_iff.mp h)

/-- **Lower bound for the sandbox** (the core of the proof of Theorem 1): whatever the agent's
learning process and preference, the agent's largest optimal stopping level under the sandbox
`φ*` gives the principal at least the payoff of the direct-experimentation level `ℓ̄`. -/
theorem sandbox_lower_bound {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {ℓs : Ω → L.Lvl}
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) :
    J M M.v ℓbar ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  obtain ⟨g, _hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hsF := hℓs.1.1
  have hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hcon
    have h1 := hℓs.1.2 (fun _ => L.bot) (isStopLevel_const _ _)
    rw [agentObj_sandbox F huW hτm hsF, if_neg hcon, agentObj_sandbox F huW hτm
      (isStopLevel_const _ _), if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact ereal_coe_le_bot h1
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (ℓbar ω) with hm_def
  have hmF : IsStopLevel F.F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hfeas.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ ℓbar ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v ℓbar ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F.F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F.F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F.F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then ℓbar ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F.F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | ℓbar ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ ω, ℓ' ω ≤ ℓbar ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact le_rfl
    · simp only [hℓ'_def, if_neg hω]; exact hmle ω
  -- the multiplier `c = g'₊(v(1, m))`
  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F.F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm).sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hopt' : IsOpt S F (M.v.comp g) (sandbox ℓbar) ℓ' := by
    refine ⟨hℓ'F, fun ℓ'' h'' => le_trans (hℓs.1.2 ℓ'' h'') ?_⟩
    rw [agentObj_sandbox F huW hτm hsF, if_pos hfeas, agentObj_sandbox F huW hτm hℓ'F,
      if_pos (ae_of_all _ hℓ'le)]
    exact EReal.coe_le_coe_iff.mpr (by rw [← hJm]; exact hJu)
  have hle' := hℓs.2 ℓ' hopt'
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : ℓbar ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = ℓbar ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v ℓbar - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm) (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith


/-! ### The sandbox is an adaptive mechanism in `Φ` -/

lemma measurableSet_lt_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | ℓ ω < l} := by
  have : {ω | ℓ ω < l} = ⋃ n : ℕ, {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ (l : ℝ) - 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lvl_lt_iff]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_stop_real_le hℓ _ l (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)

lemma measurableSet_ge_lvl {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (l : L.Lvl) : MeasurableSet[F l] {ω | l ≤ ℓ ω} := by
  have : {ω | l ≤ ℓ ω} = {ω | ℓ ω < l}ᶜ := by ext ω; simp [not_lt]
  rw [this]; exact (measurableSet_lt_lvl hℓ l).compl

lemma sandbox_adapted {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel F ℓbar)
    (l : L.Lvl) : Measurable[F l] (sandbox ℓbar l) := by
  classical
  unfold sandbox
  exact Measurable.ite (measurableSet_ge_lvl hℓbar l) measurable_const measurable_const

lemma sandbox_lsc (ℓbar : Ω → L.Lvl) (ω : Ω) : LowerSemicontinuous (fun l => sandbox ℓbar l ω) := by
  intro x y hy
  show ∀ᶠ x' in 𝓝 x, y < sandbox ℓbar x' ω
  change y < sandbox ℓbar x ω at hy
  by_cases hx : x ≤ ℓbar ω
  · rw [sandbox_apply, if_pos hx] at hy
    refine Eventually.of_forall fun x' => ?_
    by_cases h : x' ≤ ℓbar ω
    · simp only [sandbox_apply, if_pos h]; exact hy
    · simp only [sandbox_apply, if_neg h]; exact lt_of_lt_of_le hy le_top
  · rw [sandbox_apply, if_neg hx] at hy
    have : ∀ᶠ x' in 𝓝 x, ℓbar ω < x' := eventually_gt_nhds (not_le.mp hx)
    filter_upwards [this] with x' hx'
    simp only [sandbox_apply, if_neg (not_le.mpr hx')]; exact hy

lemma sandbox_toReal (ℓbar : Ω → L.Lvl) (s : L.Lvl) (ω : Ω) : (sandbox ℓbar s ω).toReal = 0 := by
  rw [sandbox_apply]; split_ifs <;> simp

lemma sandbox_progressive {F : Filtration L.Lvl m0} {ℓbar : Ω → L.Lvl}
    (hℓbar : IsStopLevel F ℓbar) : IsStronglyProgressive F (sandbox ℓbar) := by
  classical
  intro i
  -- the real-valued `min (ℓ̄, i)` is `F i`-measurable
  have hpre : ∀ r : ℝ, MeasurableSet[F i]
      ((fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r) := by
    intro r
    by_cases hr : (i : ℝ) ≤ r
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r = Set.univ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_trans (min_le_right _ _) hr
      rw [this]; exact @MeasurableSet.univ _ (F i)
    · have : (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r =
          {ω | ((ℓbar ω : L.Lvl) : ℝ) ≤ r} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, min_le_iff]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd h hr
        · exact Or.inl
      rw [this]
      exact measurableSet_stop_real_le hℓbar r i (le_of_lt (not_le.mp hr))
  have hmin : Measurable[F i] (fun ω => min ((ℓbar ω : L.Lvl) : ℝ) (i : ℝ)) := by
    letI : MeasurableSpace Ω := F i
    exact measurable_of_Iic hpre
  have hfst : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => ((p.1 : L.Lvl) : ℝ)) :=
    (measurable_subtype_coe.comp measurable_subtype_coe).comp (@measurable_fst _ _ _ (F i))
  have hsnd : Measurable[Subtype.instMeasurableSpace.prod (F i)]
      (fun p : Set.Iic i × Ω => min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)) :=
    hmin.comp (@measurable_snd _ _ Subtype.instMeasurableSpace (F i))
  have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (F i)]
      {p : Set.Iic i × Ω | ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ)} :=
    @measurableSet_le _ _ _ _ _ (Subtype.instMeasurableSpace.prod (F i)) _ _ _ _ _ hfst hsnd
  have heq : (fun p : Set.Iic i × Ω => sandbox ℓbar p.1 p.2) = fun p =>
      if ((p.1 : L.Lvl) : ℝ) ≤ min ((ℓbar p.2 : L.Lvl) : ℝ) (i : ℝ) then (0 : EReal) else ⊤ := by
    ext p
    rw [sandbox_apply]
    have hp : ((p.1 : L.Lvl) : ℝ) ≤ (i : ℝ) := p.1.2
    congr 1
    simp only [lvl_le_iff, le_min_iff, hp, and_true]
  rw [heq]
  exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable


lemma sandbox_wellPosed {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    WellPosed S (sandbox ℓbar) := by
  intro F u hu
  have huW := contW_of_prefs L M.hv hu
  have hτm := measurable_stop hℓbar
  obtain ⟨ρ, ⟨hρF, hρopt⟩, hρlarg⟩ := exists_largest M F.rc (τ := ℓbar) huW
  refine ⟨ρ, ⟨hρF.1, fun ℓ' h' => ?_⟩, fun ℓ' h' => ?_⟩
  · rw [agentObj_sandbox F huW hτm h', agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2]
    split_ifs with hc
    · exact EReal.coe_le_coe_iff.mpr (hρopt ℓ' ⟨h', hc⟩)
    · exact bot_le
  · obtain ⟨hs, hopt⟩ := h'
    have h1 := hopt ρ hρF.1
    rw [agentObj_sandbox F huW hτm hρF.1, if_pos hρF.2, agentObj_sandbox F huW hτm hs] at h1
    split_ifs at h1 with hc
    · exact hρlarg ℓ' ⟨⟨hs, hc⟩, fun ℓ'' h'' =>
        le_trans (hρopt ℓ'' h'') (EReal.coe_le_coe_iff.mp h1)⟩
    · exact absurd h1 ereal_coe_le_bot

theorem sandbox_inPhi_v2 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    InPhi_v2 S (sandbox ℓbar) := by
  refine ⟨⟨sandbox_adapted hℓbar, sandbox_lsc ℓbar, ?_⟩, sandbox_progressive hℓbar,
    sandbox_wellPosed hℓbar⟩
  have : (fun ℓ : {ℓ : Ω → L.Lvl // IsStopLevel S.G ℓ} => fun ω => (sandbox ℓbar (ℓ.1 ω) ω).toReal)
      = fun _ => fun _ => (0 : ℝ) := by
    funext ℓ ω; exact sandbox_toReal _ _ _
  rw [this]
  haveI := M.isProb
  exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const 0)

lemma outcome_spec {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    (h : ∃ ℓ, IsLStar S F u φ ℓ) :
    IsLStar S F u φ (lstar S F u φ) ∧ outcome S F u φ = payVal M F.F M.v (lstar S F u φ) := by
  have e : lstar S F u φ = h.choose := by unfold lstar; rw [dif_pos h]
  refine ⟨e ▸ h.choose_spec, ?_⟩
  unfold outcome; rw [if_pos h]

/-- `J(ℓ) = E[W(c, ℓ)]` when `ℓ` is `m`-measurable and the belief `E[θ | m]` is the constant `c`. -/
lemma J_eq_of_condExp_const (M : Model Ω) (F : Filtration L.Lvl m0) (i : L.Lvl) {ℓ : Ω → L.Lvl}
    (hℓ : Measurable[F i] ℓ) {w : StatePayoff} (hw : ContW L w) {c : ℝ}
    (hc : M.P[M.θ | F i] =ᵐ[M.P] fun _ => c) : J M w ℓ = ∫ ω, w.ind c (ℓ ω) ∂M.P := by
  haveI := M.isProb
  have hm : F i ≤ m0 := F.le i
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have ham : Measurable[F i] (fun ω => w.good (ℓ ω)) := measurable_comp_lvl hℓ hw.1
  have hbm : Measurable[F i] (fun ω => w.bad (ℓ ω)) := measurable_comp_lvl hℓ hw.2
  have hdm : Measurable[F i] (fun ω => w.good (ℓ ω) - w.bad (ℓ ω)) := ham.sub hbm
  have hdbd : ∀ ω, ‖w.good (ℓ ω) - w.bad (ℓ ω)‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]
    exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  have hb : Integrable (fun ω => w.bad (ℓ ω)) M.P := Integrable.of_bound
    (hbm.mono hm le_rfl).aestronglyMeasurable Cb
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCb _)
  have hdθ : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) M.P :=
    hθ.bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have hdc : Integrable (fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * c) M.P :=
    (integrable_const c).bdd_mul (hdm.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hdbd)
  have key : ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω ∂M.P =
      ∫ ω, (w.good (ℓ ω) - w.bad (ℓ ω)) * c ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := F i) (μ := M.P)
      hdm.stronglyMeasurable hdθ hθ
    rw [← integral_condExp hm (f := fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω)]
    refine integral_congr_ae ?_
    filter_upwards [h1, hc] with ω h h'
    have h'' : M.P[fun ω => (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω | F i] ω =
        (w.good (ℓ ω) - w.bad (ℓ ω)) * M.P[M.θ | F i] ω := h
    rw [h'', h']
  have e1 : J M w ℓ = ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * M.θ ω) ∂M.P := by
    unfold J rv
    congr 1; ext ω; rw [ind_eq]; ring
  have e2 : ∫ ω, w.ind c (ℓ ω) ∂M.P =
      ∫ ω, (w.bad (ℓ ω) + (w.good (ℓ ω) - w.bad (ℓ ω)) * c) ∂M.P := by
    congr 1; ext ω; rw [ind_eq]; ring
  rw [e1, e2, integral_add hb hdθ, integral_add hb hdc, key]

lemma J_const (M : Model Ω) (w : StatePayoff) (l : L.Lvl) :
    J M w (fun _ => l) = w.ind M.prior l := by
  haveI := M.isProb
  have hθ : Integrable M.θ M.P := Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
  unfold J rv StatePayoff.ind Model.prior
  have e : (fun ω => M.θ ω * w.good ((fun _ => l) ω : L.Lvl) + (1 - M.θ ω) * w.bad ((fun _ => l) ω : L.Lvl))
      = fun ω => M.θ ω * (w.good l - w.bad l) + w.bad l := by ext ω; ring
  rw [e, integral_add (hθ.mul_const _) (integrable_const _), integral_mul_const]
  simp; ring

end Aux

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- **Stopping immediately is optimal for the principal** (proof of Lemma 8, arXiv:2408.17398v2,
pp. 63–64): under the sandbox, continuing from the agent's largest optimal stopping level `ℓ*` to
any later stopping level `τ ≤ ℓ̄` never raises the principal's expected payoff. -/
theorem sandbox_stop_bound {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) {ℓs : Ω → L.Lvl}
    (hℓs : IsLStar S F u (sandbox ℓbar) ℓs) {τ : Ω → L.Lvl} (hτF : IsStopLevel F.F τ)
    (hlo : ∀ᵐ ω ∂M.P, ℓs ω ≤ τ ω) (hhi : ∀ᵐ ω ∂M.P, τ ω ≤ ℓbar ω) :
    J M M.v τ ≤ J M M.v ℓs := by
  classical
  haveI := M.isProb
  obtain ⟨g, _hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have hτm : Measurable ℓbar := measurable_stop hℓbar
  have hτm' : Measurable τ := measurable_stop hτF
  have hsF := hℓs.1.1
  have hfeas : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    filter_upwards [hlo, hhi] with ω h1 h2 using le_trans h1 h2
  set m : Ω → L.Lvl := fun ω => min (ℓs ω) (τ ω) with hm_def
  have hmF : IsStopLevel F.F m := isStopLevel_min hsF hτF
  have hm_ae : ∀ᵐ ω ∂M.P, m ω = ℓs ω := hlo.mono fun ω h => min_eq_left h
  have hJm : ∀ w, J M w m = J M w ℓs := fun w =>
    integral_congr_ae (hm_ae.mono fun ω h => by simp only [rv, h])
  have hmle : ∀ ω, m ω ≤ τ ω := fun ω => min_le_right _ _
  set Δ : Ω → ℝ := fun ω => rv M M.v τ ω - rv M M.v m ω with hΔ
  have hle𝓜 : stopSigma F.F m ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F m] with hD
  set A : Set Ω := {ω | 0 < D ω} with hA_def
  have hA : MeasurableSet[stopSigma F.F m] A :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hAc : MeasurableSet[stopSigma F.F m] Aᶜ := hA.compl
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then τ ω else m ω with hℓ'_def
  have hℓ'F : IsStopLevel F.F ℓ' := by
    rw [isStopLevel_iff]; intro i
    have : {ω | ℓ' ω ≤ i} = ((A ∩ {ω | m ω ≤ i}) ∩ {ω | τ ω ≤ i}) ∪ (Aᶜ ∩ {ω | m ω ≤ i}) := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [hℓ'_def, Set.mem_ofPred_eq, if_pos hω, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, hω, not_true_eq_false, false_and, or_false, true_and]
        exact ⟨fun h => ⟨le_trans (hmle ω) h, h⟩, fun h => h.2⟩
      · simp [hℓ'_def, hω]
    rw [this]
    exact ((measurableSet_stopSigma_inter hmF hA i).inter (measurableSet_stop_le hτF i)).union
      (measurableSet_stopSigma_inter hmF hAc i)
  have hℓ'le : ∀ᵐ ω ∂M.P, ℓ' ω ≤ ℓbar ω := hhi.mono fun ω h => by
    by_cases hω : ω ∈ A
    · simp only [hℓ'_def, if_pos hω]; exact h
    · simp only [hℓ'_def, if_neg hω]; exact le_trans (hmle ω) h
  -- the multiplier `c = g'₊(v(1, m))`
  set c : Ω → ℝ := fun ω => rd g (M.v.good (m ω)) with hc_def
  have hcm : Measurable[stopSigma F.F m] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hmF) hvW.1)
  have hcnn : ∀ ω, 0 ≤ c ω := fun ω => rd_nonneg _hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, |c ω| ≤ rd g (M.v.good topL) := fun ω => by
    rw [abs_of_nonneg (hcnn ω)]
    exact rd_mono hgc (v_facts M.hv (show m ω ≤ topL from le_top' (m ω))).1
  set h : Ω → ℝ := A.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F m] h := hcm.indicator hA
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, hh_def]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hcb ω)
  have hΔint : Integrable Δ M.P :=
    (integrable_rv M hvW hτm').sub (integrable_rv M hvW (measurable_stop hmF))
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hpull : ∫ ω, h ω * Δ ω ∂M.P = ∫ ω, h ω * D ω ∂M.P := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F m) (μ := M.P)
      hhm.stronglyMeasurable hhΔint hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => h ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, hℓ'_def, if_pos hω, rv]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hmle ω)
    · have e : ℓ' ω = m ω := by simp [hℓ'_def, hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  have hpos : 0 ≤ ∫ ω, h ω * D ω ∂M.P := integral_nonneg fun ω => by
    by_cases hω : ω ∈ A
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcnn ω) (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hJu : J M (M.v.comp g) m ≤ J M (M.v.comp g) ℓ' := by
    have hm' := integrable_rv M huW (measurable_stop hmF)
    have hl' := integrable_rv M huW (measurable_stop hℓ'F)
    have : J M (M.v.comp g) ℓ' - J M (M.v.comp g) m =
        ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P := by
      unfold J; rw [integral_sub hl' hm']
    have h2 : ∫ ω, h ω * Δ ω ∂M.P ≤ ∫ ω, (rv M (M.v.comp g) ℓ' ω - rv M (M.v.comp g) m ω) ∂M.P :=
      integral_mono hhΔint (hl'.sub hm') hgain
    linarith
  have hopt' : IsOpt S F (M.v.comp g) (sandbox ℓbar) ℓ' := by
    refine ⟨hℓ'F, fun ℓ'' h'' => le_trans (hℓs.1.2 ℓ'' h'') ?_⟩
    rw [agentObj_sandbox F huW hτm hsF, if_pos hfeas, agentObj_sandbox F huW hτm hℓ'F,
      if_pos hℓ'le]
    exact EReal.coe_le_coe_iff.mpr (by rw [← hJm]; exact hJu)
  have hle' := hℓs.2 ℓ' hopt'
  have hΔA : ∀ᵐ ω ∂M.P, ω ∈ A → Δ ω = 0 := by
    filter_upwards [hle', hm_ae] with ω h1 h2 hω
    have e1 : τ ω ≤ m ω := by
      simp only [hℓ'_def, if_pos hω] at h1
      rw [h2]; exact h1
    have e2 : m ω = τ ω := le_antisymm (hmle ω) e1
    simp only [hΔ, rv, e2, sub_self]
  have key : ∫ ω, Δ ω ∂M.P ≤ 0 := by
    rw [← integral_condExp hle𝓜, ← integral_add_compl (hle𝓜 _ hA) integrable_condExp]
    have h1 : ∫ ω in A, D ω ∂M.P = 0 := by
      rw [hD, setIntegral_condExp hle𝓜 hΔint hA]
      exact setIntegral_eq_zero_of_ae_eq_zero hΔA
    have h2 : ∫ ω in Aᶜ, D ω ∂M.P ≤ 0 :=
      setIntegral_nonpos (hle𝓜 _ hAc) fun ω hω => not_lt.mp hω
    linarith
  have e : J M M.v τ - J M M.v m = ∫ ω, Δ ω ∂M.P := by
    unfold J; rw [integral_sub (integrable_rv M hvW hτm') (integrable_rv M hvW (measurable_stop hmF))]
  rw [← hJm]; linarith



/-- The learning process in which the agent learns exactly what the principal learns (`F = G`). -/
def noInfo (S : Setting M L) : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩

/-- Under the sandbox the principal is guaranteed the direct-experimentation payoff. -/
lemma payVal_le_worstD_sandbox {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar) :
    ((payVal M S.G M.v ℓbar : ℝ) : EReal) ≤ worstD S (sandbox ℓbar) := by
  have hvW := contW_of_principal L M.hv
  refine le_iInf fun F => le_iInf₂ fun u hu => EReal.coe_le_coe_iff.mpr ?_
  obtain ⟨hL, he⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  rw [he, payVal_eq M hℓbar hvW, payVal_eq M hL.1.1 hvW]
  exact sandbox_lower_bound hℓbar F hu hL

/-- A dually-robust mechanism guarantees the direct-experimentation payoff against every
learning process and preference. -/
lemma payVal_le_outcome_of_solvesD {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    {φ : L.Lvl → Ω → EReal} (hφ : SolvesD_v2 S φ) (F : Learning S) {u : StatePayoff}
    (hu : u ∈ AgentPrefs M.v) : payVal M S.G M.v ℓbar ≤ outcome S F u φ := by
  have h1 := payVal_le_worstD_sandbox (M := M) hℓbar.1.1
  have h2 := hφ.2 _ (sandbox_inPhi_v2 hℓbar.1.1)
  have h3 : worstD S φ ≤ ((outcome S F u φ : ℝ) : EReal) := (iInf_le _ F).trans (iInf₂_le u hu)
  exact EReal.coe_le_coe_iff.mp (h1.trans (h2.trans h3))

/-- Two largest solutions of (O) agree almost surely. -/
lemma lstar_ae_eq {S : Setting M L} {F : Learning S} {u : StatePayoff} {φ : L.Lvl → Ω → EReal}
    {ℓ ℓ' : Ω → L.Lvl} (h : IsLStar S F u φ ℓ) (h' : IsLStar S F u φ ℓ') : ℓ =ᵐ[M.P] ℓ' := by
  filter_upwards [h.2 ℓ' h'.1, h'.2 ℓ h.1] with ω h1 h2 using le_antisymm h2 h1

end Aux

open Aux in
/-- **With no extra information the agent stops at `ℓ̄`** (proof of Lemma 5, Step 2,
arXiv:2408.17398v2, pp. 59–60): under every dually-robust mechanism `φ`, an agent who learns
exactly what the principal learns (`F = G`) stops, at her largest optimal stopping level, at the
principal's direct-experimentation level `ℓ̄`, whatever her preference `U ∈ 𝓤`. -/
theorem dualRobust_noInfo_lstar {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v)
    (ℓ : Ω → L.Lvl) (hℓ : IsLStar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ ℓ) :
    ℓ =ᵐ[M.P] ℓbar := by
  have h1 := payVal_le_outcome_of_solvesD hℓbar hφ ⟨S.G, S.G_rc, fun _ => le_rfl⟩ hu
  obtain ⟨hL, he⟩ := outcome_spec ⟨ℓ, hℓ⟩
  rw [he] at h1
  have hopt : IsPrincipalOpt S (lstar S ⟨S.G, S.G_rc, fun _ => le_rfl⟩ u φ) :=
    ⟨hL.1.1, fun ℓ' hℓ' => (hℓbar.1.2 ℓ' hℓ').trans h1⟩
  exact (lstar_ae_eq hℓ hL).trans (huniq _ _ hopt hℓbar.1)

end RobustTechReg

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

instance : TopologicalSpace.PseudoMetrizableSpace EReal :=
  haveI := TopologicalSpace.metrizableSpace_of_t3_secondCountable EReal
  inferInstance

/-- A `G`-progressive mechanism evaluated at a measurable level is measurable. -/
lemma phi_stop_measurable {S : Setting M L} {φ : L.Lvl → Ω → EReal}
    (hφp : IsStronglyProgressive S.G φ) (F : Learning S) {ℓ : Ω → L.Lvl}
    (hℓ : IsStopLevel F.F ℓ) : Measurable (fun ω => φ (ℓ ω) ω) := by
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have h := (hφp topL).measurable
  have hg : Measurable[m0, Subtype.instMeasurableSpace.prod (S.G topL)]
      (fun ω => ((⟨ℓ ω, (le_top' (ℓ ω) : ℓ ω ≤ topL)⟩ : Set.Iic topL), ω)) := by
    refine Measurable.prodMk ?_ (measurable_id'' (S.G.le topL))
    exact (measurable_stop hℓ).subtype_mk
  exact h.comp hg

lemma eExp_eq_bot_of_ae (P : Measure Ω) {X : Ω → EReal} {B : Set Ω} (hB : MeasurableSet B)
    (hpos : P B ≠ 0) (hX : ∀ᵐ ω ∂P, ω ∈ B → X ω = ⊥) : eExp P X = ⊥ := by
  classical
  have h : X =ᵐ[P] fun ω => if ω ∈ B then ⊥ else X ω := by
    filter_upwards [hX] with ω hω
    by_cases hb : ω ∈ B
    · rw [if_pos hb]; exact hω hb
    · rw [if_neg hb]
  rw [eExp_congr_ae P h]
  exact eExp_eq_bot P hB hpos fun ω hω => by simp [hω]

lemma eExp_eq_coe_of_ae (P : Measure Ω) {X : Ω → EReal} {f : Ω → ℝ} (hf : Integrable f P)
    (h : ∀ᵐ ω ∂P, X ω = ((f ω : ℝ) : EReal)) : eExp P X = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  rw [eExp_congr_ae P h]; exact eExp_coe P hf

lemma lintegral_neg_ne_top_of_eExp_ne_bot (P : Measure Ω) {X : Ω → EReal} (h : eExp P X ≠ ⊥) :
    ∫⁻ ω, (-X ω).toENNReal ∂P ≠ ⊤ := by
  intro htop; apply h; unfold eExp; rw [if_pos htop]

/-- **Weak dominance in Lemma 8** (arXiv:2408.17398v2, Appendix A.5, Lemma 8, pp. 63–64): a
mechanism that imposes the hard limit `ℓ̄` (`φ_l = +∞` above `ℓ̄`), whose transfers decrease up to
`ℓ̄` path by path, and whose transfer at `ℓ̄` is finite, never does better for the principal than
the sandbox `φ* = φ*(ℓ̄)`, whatever the agent's learning process and preference. -/
theorem lemma8_weak {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsStopLevel S.G ℓbar)
    {φ : L.Lvl → Ω → EReal} (hφ : InPhi_v2 S φ)
    (hlim : ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hdec : ∀ᵐ ω ∂M.P, ∀ a b : L.Lvl, a ≤ b → b ≤ ℓbar ω → φ b ω ≤ φ a ω)
    (hfin : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥)
    (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v) :
    outcome S F u φ ≤ outcome S F u (sandbox ℓbar) := by
  classical
  haveI := M.isProb
  have huW := contW_of_prefs L M.hv hu
  have hvW := contW_of_principal L M.hv
  have hτm := measurable_stop hℓbar
  have hbarF : IsStopLevel F.F ℓbar :=
    isStopLevel_iff.2 fun i => F.finer i _ (measurableSet_stop_le hℓbar i)
  obtain ⟨hLφ, heφ⟩ := outcome_spec (hφ.2.2 F u hu)
  obtain ⟨hLs, hes⟩ := outcome_spec ((sandbox_inPhi_v2 hℓbar).2.2 F u hu)
  set ℓφ := lstar S F u φ with hℓφ_def
  set ℓs := lstar S F u (sandbox ℓbar) with hℓs_def
  have hφF := hLφ.1.1
  have hsF := hLs.1.1
  rw [heφ, hes, payVal_eq M hφF hvW, payVal_eq M hsF hvW]
  have hmeasφ : ∀ ℓ, IsStopLevel F.F ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable hφ.2.1 F hℓ
  set U : (Ω → L.Lvl) → Ω → ℝ := fun ℓ ω => u.ind (belief M F.F ℓ ω) (ℓ ω) with hU
  have hUint : ∀ ℓ, IsStopLevel F.F ℓ → Integrable (U ℓ) M.P :=
    fun ℓ hℓ => integrable_ind_belief M hℓ huW
  have hUJ : ∀ ℓ, IsStopLevel F.F ℓ → ∫ ω, U ℓ ω ∂M.P = J M u ℓ :=
    fun ℓ hℓ => payVal_eq M hℓ huW
  have hobj : ∀ ℓ, agentObj S F u φ ℓ = eExp M.P (fun ω => ((U ℓ ω : ℝ) : EReal) - φ (ℓ ω) ω) :=
    fun ℓ => rfl
  -- the transfer at `ℓ̄` is integrable
  have hbarInt : Integrable (fun ω => (φ (ℓbar ω) ω).toReal) M.P :=
    memLp_one_iff_integrable.1 (hφ.1.2.2.memLp ⟨ℓbar, hℓbar⟩)
  -- the objective at `ℓ̄` is finite
  have hobjbar : agentObj S F u φ ℓbar =
      ((∫ ω, (U ℓbar ω - (φ (ℓbar ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hbarF).sub hbarInt) ?_
    filter_upwards [hfin] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2]
  have hbarne : agentObj S F u φ ℓbar ≠ ⊥ := by rw [hobjbar]; exact EReal.coe_ne_bot _
  have hφne : agentObj S F u φ ℓφ ≠ ⊥ := fun h =>
    hbarne (le_bot_iff.mp (h ▸ hLφ.1.2 ℓbar hbarF))
  -- Step A: the agent never exceeds `ℓ̄` under `φ`
  have hA : ∀ᵐ ω ∂M.P, ℓφ ω ≤ ℓbar ω := by
    by_contra hcon
    have hB : MeasurableSet {ω | ℓbar ω < ℓφ ω} := measurableSet_lt hτm (measurable_stop hφF)
    have hpos : M.P {ω | ℓbar ω < ℓφ ω} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [not_le] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos ?_
    filter_upwards [hlim] with ω hω hb
    rw [hω _ hb]; exact EReal.sub_top _
  -- the sandbox agent never exceeds `ℓ̄`
  have hS : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓbar ω := by
    by_contra hcon
    have h1 := hLs.1.2 (fun _ => L.bot) (isStopLevel_const _ _)
    rw [agentObj_sandbox F huW hτm hsF, if_neg hcon, agentObj_sandbox F huW hτm
      (isStopLevel_const _ _), if_pos (ae_of_all _ fun ω => bot_le' _)] at h1
    exact ereal_coe_le_bot h1
  -- the transfer at `ℓ*` is a.s. finite
  have hφtop : ∀ᵐ ω ∂M.P, φ (ℓφ ω) ω ≠ ⊤ := by
    by_contra hcon
    have hB : MeasurableSet {ω | φ (ℓφ ω) ω = ⊤} :=
      hmeasφ ℓφ hφF (measurableSet_singleton ⊤)
    have hpos : M.P {ω | φ (ℓφ ω) ω = ⊤} ≠ 0 := by
      rw [ae_iff] at hcon
      simpa only [ne_eq, not_not] using hcon
    apply hφne
    rw [hobj]
    refine eExp_eq_bot_of_ae M.P hB hpos (ae_of_all _ fun ω hω => ?_)
    rw [Set.mem_ofPred_eq] at hω
    rw [hω]; exact EReal.sub_top _
  -- pointwise facts
  have hgood : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓφ ω) ω ∧ φ (ℓφ ω) ω ≠ ⊤ ∧ φ (ℓφ ω) ω ≠ ⊥ := by
    filter_upwards [hdec, hfin, hA, hφtop] with ω hd hf ha ht
    have h1 := hd (ℓφ ω) (ℓbar ω) ha le_rfl
    exact ⟨h1, ht, fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1))⟩
  -- integrability of the transfer at `ℓ*`
  have hφInt : Integrable (fun ω => (φ (ℓφ ω) ω).toReal) M.P := by
    have hm : Measurable (fun ω => (φ (ℓφ ω) ω).toReal) :=
      measurable_ereal_toReal.comp (hmeasφ ℓφ hφF)
    have hlin := lintegral_neg_ne_top_of_eExp_ne_bot M.P (by rw [← hobj]; exact hφne)
    have hpm : AEMeasurable (fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal) M.P :=
      measurable_ereal_toENNReal.comp_aemeasurable ((((hUint _ hφF).1.aemeasurable.coe_real_ereal).sub
        (hmeasφ ℓφ hφF).aemeasurable).neg)
    have hpos := integrable_toReal_of_lintegral_ne_top hpm hlin
    refine integrable_of_le_of_le hm.aestronglyMeasurable (g₁ := fun ω => (φ (ℓbar ω) ω).toReal)
      (g₂ := fun ω => (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)).toENNReal.toReal + U ℓφ ω)
      ?_ ?_ hbarInt (hpos.add (hUint _ hφF))
    · filter_upwards [hgood, hfin] with ω hg hf
      exact EReal.toReal_le_toReal hg.1 hf.2 hg.2.1
    · filter_upwards [hgood] with ω hg
      have e : (-(((U ℓφ ω : ℝ) : EReal) - φ (ℓφ ω) ω)) =
          (((φ (ℓφ ω) ω).toReal - U ℓφ ω : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hg.2.1 hg.2.2, ← EReal.coe_sub, ← EReal.coe_neg]
        congr 1; simp
      rw [e, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal']
      have := le_max_left ((φ (ℓφ ω) ω).toReal - U ℓφ ω) 0
      linarith
  have hobjφ : agentObj S F u φ ℓφ =
      ((∫ ω, (U ℓφ ω - (φ (ℓφ ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ hφF).sub hφInt) ?_
    filter_upwards [hgood] with ω hω
    rw [EReal.coe_sub, EReal.coe_toReal hω.2.1 hω.2.2]
  -- Step B: `ℓ* (φ) ≥ ℓ* (φ*)` via `ℓ₁ = ℓ* (φ) ∨ ℓ* (φ*)`
  set ℓ1 : Ω → L.Lvl := fun ω => max (ℓφ ω) (ℓs ω) with hℓ1
  set ℓ0 : Ω → L.Lvl := fun ω => min (ℓφ ω) (ℓs ω) with hℓ0
  have h1F : IsStopLevel F.F ℓ1 := isStopLevel_max hφF hsF
  have h0F : IsStopLevel F.F ℓ0 := isStopLevel_min hφF hsF
  have hgood1 : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≤ φ (ℓ1 ω) ω ∧ φ (ℓ1 ω) ω ≤ φ (ℓφ ω) ω := by
    filter_upwards [hdec, hA, hS] with ω hd ha hs
    have hle : ℓ1 ω ≤ ℓbar ω := max_le ha hs
    exact ⟨hd _ _ hle le_rfl, hd _ _ (le_max_left _ _) hle⟩
  have h1Int : Integrable (fun ω => (φ (ℓ1 ω) ω).toReal) M.P := by
    refine integrable_of_le_of_le
      (measurable_ereal_toReal.comp (hmeasφ ℓ1 h1F)).aestronglyMeasurable ?_ ?_ hbarInt hφInt
    · filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.1 hf.2 (ne_top_of_le_ne_top hg.2.1 h1.2)
    · filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.2 (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1))) hg.2.1
  have hobj1 : agentObj S F u φ ℓ1 =
      ((∫ ω, (U ℓ1 ω - (φ (ℓ1 ω) ω).toReal) ∂M.P : ℝ) : EReal) := by
    rw [hobj]
    refine eExp_eq_coe_of_ae M.P ((hUint _ h1F).sub h1Int) ?_
    filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
    rw [EReal.coe_sub, EReal.coe_toReal (ne_top_of_le_ne_top hg.2.1 h1.2)
      (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1)))]
  -- `J u ℓ₁ ≥ J u ℓ*(φ)` from the sandbox optimality of `ℓ*(φ*)`
  have hJ0 : J M u ℓ0 ≤ J M u ℓs := by
    have h := hLs.1.2 ℓ0 h0F
    have hf0 : ∀ᵐ ω ∂M.P, ℓ0 ω ≤ ℓbar ω := hS.mono fun ω h => le_trans (min_le_right _ _) h
    rw [agentObj_sandbox F huW hτm h0F, if_pos hf0, agentObj_sandbox F huW hτm hsF, if_pos hS] at h
    exact EReal.coe_le_coe_iff.mp h
  have hJ1 : J M u ℓφ ≤ J M u ℓ1 := by
    have := J_max_min M huW (measurable_stop hφF) (measurable_stop hsF)
    linarith
  have hopt1 : IsOpt S F u φ ℓ1 := by
    refine ⟨h1F, fun ℓ' hℓ' => le_trans (hLφ.1.2 ℓ' hℓ') ?_⟩
    rw [hobjφ, hobj1, EReal.coe_le_coe_iff,
      integral_sub (hUint _ hφF) hφInt, integral_sub (hUint _ h1F) h1Int, hUJ _ hφF, hUJ _ h1F]
    have : ∫ ω, (φ (ℓ1 ω) ω).toReal ∂M.P ≤ ∫ ω, (φ (ℓφ ω) ω).toReal ∂M.P := by
      refine integral_mono_ae h1Int hφInt ?_
      filter_upwards [hgood1, hgood, hfin] with ω h1 hg hf
      exact EReal.toReal_le_toReal h1.2 (fun hb => hf.2 (le_bot_iff.mp (hb ▸ h1.1))) hg.2.1
    linarith
  have hB : ∀ᵐ ω ∂M.P, ℓs ω ≤ ℓφ ω := by
    filter_upwards [hLφ.2 ℓ1 hopt1] with ω hω
    exact le_trans (le_max_right _ _) hω
  exact sandbox_stop_bound hℓbar F hu hLs hφF hB hA

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma v_sign {v : StatePayoff} (hv : IsPrincipalPayoff v) (l : L.Lvl) :
    0 ≤ v.good l ∧ v.bad l ≤ 0 := by
  have hl0 : (0 : ℝ) ≤ l := L.nonneg l.2
  have h1 : v.good 0 ≤ v.good l := hv.good_strictMono.monotoneOn (le_refl (0:ℝ)) hl0 hl0
  have h2 : v.bad l ≤ v.bad 0 := hv.bad_strictAnti.antitoneOn (le_refl (0:ℝ)) hl0 hl0
  rw [hv.good_zero] at h1; rw [hv.bad_zero] at h2
  exact ⟨h1, h2⟩

/-- The kinked preference `g(y) = max(y, α y)`, `α ≥ 1`. -/
noncomputable def kink (α : ℝ) : ℝ → ℝ := fun y => max y (α * y)

lemma kink_mem {v : StatePayoff} {α : ℝ} (hα : 1 ≤ α) : v.comp (kink α) ∈ AgentPrefs v := by
  refine ⟨kink α, ?_, ?_, rfl⟩
  · intro y z hyz
    simp only [kink]
    have : α * y < α * z := by nlinarith
    exact max_lt (lt_of_lt_of_le hyz (le_max_left _ _)) (lt_of_lt_of_le this (le_max_right _ _))
  · have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => y) := convexOn_id convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun y : ℝ => α * y) := by
      have := (convexOn_id (𝕜 := ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))).smul (by linarith : (0:ℝ) ≤ α)
      simpa [smul_eq_mul] using this
    have := h1.sup h2
    exact this

lemma rv_kink {v : StatePayoff} (hv : IsPrincipalPayoff v) {α : ℝ} (hα : 1 ≤ α) (M : Model Ω)
    (hMv : M.v = v) (ℓ : Ω → L.Lvl) (ω : Ω) :
    rv M (v.comp (kink α)) ℓ ω = α * (M.θ ω * v.good (ℓ ω)) + (1 - M.θ ω) * v.bad (ℓ ω) := by
  obtain ⟨h1, h0⟩ := v_sign hv (ℓ ω)
  simp only [rv, StatePayoff.ind, StatePayoff.comp, Function.comp, kink]
  rw [max_eq_right (by nlinarith), max_eq_left (by nlinarith)]
  ring

open Classical in
lemma isStopLevel_piece {F : Filtration L.Lvl m0} {ℓ s : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (hs : IsStopLevel F s) {A : Set Ω} (hA : MeasurableSet[stopSigma F ℓ] A)
    (hAs : ∀ ω ∈ A, ℓ ω ≤ s ω) :
    IsStopLevel F (fun ω => if ω ∈ A then s ω else ℓ ω) := by
  classical
  rw [isStopLevel_iff]
  intro i
  have hAi := measurableSet_stopSigma_inter hℓ hA i
  have e : {ω | (if ω ∈ A then s ω else ℓ ω) ≤ i} =
      ((A ∩ {ω | ℓ ω ≤ i}) ∩ {ω | s ω ≤ i}) ∪ ({ω | ℓ ω ≤ i} \ (A ∩ {ω | ℓ ω ≤ i})) := by
    ext ω
    by_cases hω : ω ∈ A
    · simp only [hω, if_true, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
        true_and, not_and]
      constructor
      · intro h; exact Or.inl ⟨le_trans (hAs ω hω) h, h⟩
      · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
        · exact h
        · exact absurd h1 h2
    · simp [hω]
  rw [e]
  exact (hAi.inter (measurableSet_stop_le hs i)).union ((measurableSet_stop_le hℓ i).diff hAi)

/-- Under `0 < µ₀₋`, a principal-observable event of positive probability has positive
probability of the good state. -/
lemma pos_good {S : Setting M L} (hprior : 0 < M.prior) {A : Set Ω}
    (hA : MeasurableSet[Filtration.top' S.G] A) (hpos : M.P A ≠ 0) :
    M.P (A ∩ {ω | M.θ ω = 1}) ≠ 0 := by
  haveI := M.isProb
  have hAm : MeasurableSet A := Filtration.top'_le S.G A hA
  have h1m : MeasurableSet {ω | M.θ ω = 1} := M.θ_meas (measurableSet_singleton 1)
  have h0m : MeasurableSet {ω | M.θ ω = 0} := M.θ_meas (measurableSet_singleton 0)
  have hsplit : A ⊆ (A ∩ {ω | M.θ ω = 1}) ∪ (A ∩ {ω | M.θ ω = 0}) := by
    intro ω hω
    rcases M.θ_binary ω with h | h
    · exact Or.inr ⟨hω, h⟩
    · exact Or.inl ⟨hω, h⟩
  intro h1
  apply hpos
  refine le_antisymm (le_trans (measure_mono hsplit) (le_trans (measure_union_le _ _) ?_)) bot_le
  rw [h1, zero_add]
  -- the bad-state part is null
  by_cases hp1 : M.prior < 1
  · obtain ⟨h01, _⟩ := S.absCont hprior hp1
    have hz1 : (M.stateLaw 1).trim (Filtration.top'_le S.G) A = 0 := by
      rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 1))]
      have : M.θ ⁻¹' {1} ∩ A = A ∩ {ω | M.θ ω = 1} := by
        ext ω; simp [and_comm]
      rw [this, h1, mul_zero]
    have hz0 := h01 hz1
    rw [trim_measurableSet_eq _ hA, Model.stateLaw, cond_apply (M.θ_meas (measurableSet_singleton 0))]
      at hz0
    have hne : (M.P (M.θ ⁻¹' {0}))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    have : M.θ ⁻¹' {0} ∩ A = A ∩ {ω | M.θ ω = 0} := by
      ext ω; simp [and_comm]
    rw [this] at hz0
    exact le_of_eq ((mul_eq_zero.1 hz0).resolve_left hne)
  · -- `µ₀₋ = 1`: the bad state is null
    have hp : M.prior = 1 := le_antisymm
      (by
        unfold Model.prior
        calc ∫ ω, M.θ ω ∂M.P ≤ ∫ _ω, (1:ℝ) ∂M.P :=
              integral_mono_of_nonneg (ae_of_all _ fun ω => θ_nonneg M ω) (integrable_const _)
                (ae_of_all _ fun ω => θ_le_one M ω)
          _ = 1 := by simp)
      (not_lt.1 hp1)
    have hint : Integrable M.θ M.P :=
      Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)
    have h0 : ∫ ω, (1 - M.θ ω) ∂M.P = 0 := by
      rw [integral_sub (integrable_const _) hint]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      unfold Model.prior at hp; rw [hp]; ring
    have hae := (integral_eq_zero_iff_of_nonneg (f := fun ω => 1 - M.θ ω) (fun ω => by
      have := θ_le_one M ω; simp only [Pi.zero_apply]; linarith)
      ((integrable_const _).sub hint)).1 h0
    have : M.P {ω | M.θ ω = 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω h
      change 1 - M.θ ω = 0 at hω
      change M.θ ω = 0 at h
      rw [h] at hω; norm_num at hω
    exact le_trans (measure_mono Set.inter_subset_right) this.le

/-- **Lemma 4 (necessity of the limit), with `F = G`** (arXiv:2408.17398v2, Appendix A.4,
Lemma 4, pp. 55–57). -/
theorem lemma4 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (hprior : 0 < M.prior) {φ : L.Lvl → Ω → EReal}
    (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ) {s : Ω → L.Lvl} (hs : IsStopLevel S.G s)
    {A : Set Ω} (hA : MeasurableSet[stopSigma S.G ℓbar] A) (hAs : ∀ ω ∈ A, ℓbar ω < s ω)
    (hpos : M.P A ≠ 0) : ∫⁻ ω in A, (φ (s ω) ω).toENNReal ∂M.P = ⊤ := by
  classical
  haveI := M.isProb
  by_contra hfin
  set Gl : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩ with hGl
  have hbarG : IsStopLevel S.G ℓbar := hℓbar.1.1
  have hAm : MeasurableSet A := stopSigma_le S.G ℓbar A hA
  have hAtop : MeasurableSet[Filtration.top' S.G] A :=
    (measurableSet_stopSigma_iff_aux hbarG hA).1
  have hθA := pos_good (S := S) hprior hAtop hpos
  have hvW := contW_of_principal L M.hv
  have hsm := measurable_stop hs
  have hbm := measurable_stop hbarG
  -- measurability of `φ` at `G`-stopping levels
  have hmeasφ : ∀ ℓ, IsStopLevel S.G ℓ → Measurable (fun ω => φ (ℓ ω) ω) :=
    fun ℓ hℓ => phi_stop_measurable (F := Gl) hφ.1.2.1 hℓ
  have hD : ∀ ℓ, IsStopLevel S.G ℓ → Integrable (fun ω => (φ (ℓ ω) ω).toReal) M.P :=
    fun ℓ hℓ => memLp_one_iff_integrable.1 (hφ.1.1.2.2.memLp ⟨ℓ, hℓ⟩)
  -- `φ_s` is finite a.s. on `A`
  have hsA : ∀ᵐ ω ∂M.P, ω ∈ A → φ (s ω) ω ≠ ⊤ := by
    have h := ae_lt_top' (μ := M.P.restrict A)
      (measurable_ereal_toENNReal.comp (hmeasφ s hs)).aemeasurable hfin
    rw [ae_restrict_iff' hAm] at h
    filter_upwards [h] with ω hω hωA
    have := hω hωA
    simp only [Function.comp] at this
    intro htop; rw [htop] at this; simp at this
  -- the constants of the construction
  set f1 : Ω → ℝ := fun ω => M.θ ω * (M.v.good (s ω) - M.v.good (ℓbar ω)) with hf1
  set f0 : Ω → ℝ := fun ω => (1 - M.θ ω) * (M.v.bad (s ω) - M.v.bad (ℓbar ω)) with hf0
  obtain ⟨Ca, hCa⟩ := exists_bound _ hvW.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hvW.2
  have hga := measurable_comp_lvl hsm hvW.1
  have hgb := measurable_comp_lvl hbm hvW.1
  have hba := measurable_comp_lvl hsm hvW.2
  have hbb := measurable_comp_lvl hbm hvW.2
  have hf1i : Integrable f1 M.P := by
    refine Integrable.of_bound (M.θ_meas.mul (hga.sub hgb)).aestronglyMeasurable (Ca + Ca)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf1]
    simp only
    rw [abs_mul]
    have := θ_abs_le M ω
    have h2 : |M.v.good (s ω) - M.v.good (ℓbar ω)| ≤ Ca + Ca :=
      (abs_sub _ _).trans (add_le_add (hCa _) (hCa _))
    nlinarith [abs_nonneg (M.θ ω), abs_nonneg (M.v.good (s ω) - M.v.good (ℓbar ω))]
  have hf0i : Integrable f0 M.P := by
    refine Integrable.of_bound ((measurable_const.sub M.θ_meas).mul (hba.sub hbb)).aestronglyMeasurable
      (Cb + Cb) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hf0]
    simp only
    rw [abs_mul]
    have h1 : |1 - M.θ ω| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [θ_nonneg M ω, θ_le_one M ω]
    have h2 : |M.v.bad (s ω) - M.v.bad (ℓbar ω)| ≤ Cb + Cb :=
      (abs_sub _ _).trans (add_le_add (hCb _) (hCb _))
    nlinarith [abs_nonneg (1 - M.θ ω), abs_nonneg (M.v.bad (s ω) - M.v.bad (ℓbar ω))]
  set c1 : ℝ := ∫ ω in A, f1 ω ∂M.P with hc1
  set c0 : ℝ := ∫ ω in A, f0 ω ∂M.P with hc0
  set K : ℝ := ∫ ω in A, ((φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) ∂M.P with hK
  have hc1pos : 0 < c1 := by
    rw [hc1, setIntegral_pos_iff_support_of_nonneg_ae _ hf1i.integrableOn]
    · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hθA) (measure_mono ?_)
      rintro ω ⟨hωA, hω1⟩
      refine ⟨?_, hωA⟩
      simp only [Function.mem_support, hf1, Set.mem_ofPred_eq] at hω1 ⊢
      rw [hω1, one_mul]
      have hlt := hAs ω hωA
      have := M.hv.good_strictMono (L.nonneg (ℓbar ω).2) (L.nonneg (s ω).2) hlt
      linarith
    · rw [EventuallyLE, ae_restrict_iff' hAm]
      refine ae_of_all _ fun ω hωA => ?_
      simp only [Pi.zero_apply, hf1]
      exact mul_nonneg (θ_nonneg M ω) (by
        have := (v_facts M.hv (hAs ω hωA).le).1; linarith)
  set α : ℝ := max 1 ((K - c0) / c1) with hα
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαc : K - c0 ≤ α * c1 := by
    have : (K - c0) / c1 ≤ α := le_max_right _ _
    rwa [div_le_iff₀ hc1pos] at this
  set u : StatePayoff := M.v.comp (kink α) with hu_def
  have hu : u ∈ AgentPrefs M.v := kink_mem hα1
  have huW := contW_of_prefs L M.hv hu
  -- the agent's largest optimal level is `ℓ̄`
  obtain ⟨ℓs, hLs⟩ := hφ.1.2.2 Gl u hu
  have hae : ℓs =ᵐ[M.P] ℓbar := dualRobust_noInfo_lstar S ℓbar hℓbar huniq φ hφ u hu ℓs hLs
  have hsG : IsStopLevel S.G ℓs := hLs.1.1
  -- the deviation
  set ℓ' : Ω → L.Lvl := fun ω => if ω ∈ A then s ω else ℓbar ω with hℓ'
  have hℓ'G : IsStopLevel S.G ℓ' := isStopLevel_piece hbarG hs hA fun ω hω => (hAs ω hω).le
  -- `ℓ'` is optimal as well
  have hge : agentObj S Gl u φ ℓs ≤ agentObj S Gl u φ ℓ' := by
    by_cases hbot : agentObj S Gl u φ ℓs = ⊥
    · rw [hbot]; exact bot_le
    have htop : ∀ᵐ ω ∂M.P, φ (ℓs ω) ω ≠ ⊤ := by
      by_contra hcon
      have hB : MeasurableSet {ω | φ (ℓs ω) ω = ⊤} := hmeasφ ℓs hsG (measurableSet_singleton ⊤)
      have hpos' : M.P {ω | φ (ℓs ω) ω = ⊤} ≠ 0 := by
        rw [ae_iff] at hcon
        simpa only [ne_eq, not_not] using hcon
      apply hbot
      refine eExp_eq_bot_of_ae M.P hB hpos' (ae_of_all _ fun ω hω => ?_)
      rw [Set.mem_ofPred_eq] at hω
      rw [hω]; exact EReal.sub_top _
    have hfin_s : ∀ᵐ ω ∂M.P, φ (ℓs ω) ω ≠ ⊤ ∧ φ (ℓs ω) ω ≠ ⊥ := by
      filter_upwards [htop, hninf ℓs hsG] with ω h1 h2 using ⟨h1, h2⟩
    have hfin_bar : ∀ᵐ ω ∂M.P, φ (ℓbar ω) ω ≠ ⊤ ∧ φ (ℓbar ω) ω ≠ ⊥ := by
      filter_upwards [hfin_s, hae] with ω h he using he ▸ h
    have hfin' : ∀ᵐ ω ∂M.P, φ (ℓ' ω) ω ≠ ⊤ ∧ φ (ℓ' ω) ω ≠ ⊥ := by
      filter_upwards [hfin_bar, hsA, hninf s hs] with ω hb ha hn
      by_cases hω : ω ∈ A
      · simp only [hℓ', hω, if_true]; exact ⟨ha hω, hn⟩
      · simp only [hℓ', hω, if_false]; exact hb
    have hUs := integrable_ind_belief M hsG huW
    have hU' := integrable_ind_belief M hℓ'G huW
    have e1 : agentObj S Gl u φ ℓs =
        ((J M u ℓs - ∫ ω, (φ (ℓs ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hUs.sub (hD ℓs hsG))
        (X := fun ω => ((u.ind (belief M S.G ℓs ω) (ℓs ω) : ℝ) : EReal) - φ (ℓs ω) ω)
        (by filter_upwards [hfin_s] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hUs (hD ℓs hsG)]
      congr 2
      exact payVal_eq M hsG huW
    have e2 : agentObj S Gl u φ ℓ' =
        ((J M u ℓ' - ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P : ℝ) : EReal) := by
      have := eExp_eq_coe_of_ae M.P (hU'.sub (hD ℓ' hℓ'G))
        (X := fun ω => ((u.ind (belief M S.G ℓ' ω) (ℓ' ω) : ℝ) : EReal) - φ (ℓ' ω) ω)
        (by filter_upwards [hfin'] with ω hω
            simp only [Pi.sub_apply]
            rw [EReal.coe_sub, EReal.coe_toReal hω.1 hω.2])
      unfold agentObj
      rw [this]; simp only [Pi.sub_apply]; rw [integral_sub hU' (hD ℓ' hℓ'G)]
      congr 2
      exact payVal_eq M hℓ'G huW
    rw [e1, e2, EReal.coe_le_coe_iff]
    -- reduce to `ℓ̄`
    have hJs : J M u ℓs = J M u ℓbar := by
      unfold J
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω h
      simp only [rv, h]
    have hφs : ∫ ω, (φ (ℓs ω) ω).toReal ∂M.P = ∫ ω, (φ (ℓbar ω) ω).toReal ∂M.P := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω h
      simp only [h]
    rw [hJs, hφs]
    -- the payoff difference
    have hJ : J M u ℓ' - J M u ℓbar = α * c1 + c0 := by
      unfold J
      rw [← integral_sub (integrable_rv M huW (measurable_stop hℓ'G)) (integrable_rv M huW hbm)]
      have : (fun ω => rv M u ℓ' ω - rv M u ℓbar ω) = A.indicator (fun ω => α * f1 ω + f0 ω) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, hu_def, rv_kink M.hv hα1 M rfl, rv_kink M.hv hα1 M rfl]
          simp only [hℓ', hω, if_true, hf1, hf0]; ring
        · rw [Set.indicator_of_notMem hω]
          simp only [rv, hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm, integral_add ((hf1i.const_mul α).integrableOn) hf0i.integrableOn,
        integral_const_mul]
    have hΦ : ∫ ω, (φ (ℓ' ω) ω).toReal ∂M.P - ∫ ω, (φ (ℓbar ω) ω).toReal ∂M.P = K := by
      rw [← integral_sub (hD ℓ' hℓ'G) (hD ℓbar hbarG)]
      have : (fun ω => (φ (ℓ' ω) ω).toReal - (φ (ℓbar ω) ω).toReal) =
          A.indicator (fun ω => (φ (s ω) ω).toReal - (φ (ℓbar ω) ω).toReal) := by
        ext ω
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; simp only [hℓ', hω, if_true]
        · rw [Set.indicator_of_notMem hω]; simp only [hℓ', hω, if_false, sub_self]
      rw [this, integral_indicator hAm]
    linarith
  have hopt : IsOpt S Gl u φ ℓ' := ⟨hℓ'G, fun ℓ'' h => (hLs.1.2 ℓ'' h).trans hge⟩
  have hle := hLs.2 ℓ' hopt
  apply hpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hle, hae] with ω h1 h2 hωA
  simp only [hℓ', hωA, if_true] at h1
  rw [h2] at h1
  exact absurd (hAs ω hωA) (not_lt.2 h1)

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma atState_eq_rv (M : Model Ω) (w : StatePayoff) (s : Ω → L.Lvl) (ω : Ω) :
    w.atState (M.θ ω) (s ω) = rv M w s ω := by
  unfold StatePayoff.atState rv StatePayoff.ind
  rcases M.θ_binary ω with h | h <;> rw [h] <;> norm_num

lemma ospObj_eq (M : Model Ω) (A : Set Ω) (ε : ℝ) (s : Ω → L.Lvl) :
    ospObj M A ε s = J M M.v s - ε * ∫ ω in A, rv M M.v s ω ∂M.P := by
  unfold ospObj J
  simp only [atState_eq_rv]

/-- **Lemma 13** (Online Appendix, p. OA-1). -/
theorem lemma13 {S : Setting M L} {A : Set Ω} (hA : MeasurableSet A)
    (hAθ : A ⊆ {ω | M.θ ω = 1}) {ℓ₀ : Ω → L.Lvl} {ε₁ ε₂ : ℝ} (hε : ε₂ < ε₁)
    {η₁ η₂ : Ω → L.Lvl} (hη₁ : SolvesOSP S A ε₁ ℓ₀ η₁) (hη₂ : SolvesOSP S A ε₂ ℓ₀ η₂) :
    SolvesOSP S A ε₁ ℓ₀ (fun ω => min (η₁ ω) (η₂ ω)) ∧
      SolvesOSP S A ε₂ ℓ₀ (fun ω => max (η₁ ω) (η₂ ω)) := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  set mn : Ω → L.Lvl := fun ω => min (η₁ ω) (η₂ ω) with hmn
  set mx : Ω → L.Lvl := fun ω => max (η₁ ω) (η₂ ω) with hmx
  have hmnG : IsStopLevel S.G mn := isStopLevel_min hη₁.1 hη₂.1
  have hmxG : IsStopLevel S.G mx := isStopLevel_max hη₁.1 hη₂.1
  have hmnF : ∀ᵐ ω ∂M.P, ℓ₀ ω ≤ mn ω := by
    filter_upwards [hη₁.2.1, hη₂.2.1] with ω h1 h2 using le_min h1 h2
  have hmxF : ∀ᵐ ω ∂M.P, ℓ₀ ω ≤ mx ω := by
    filter_upwards [hη₁.2.1] with ω h1 using le_trans h1 (le_max_left _ _)
  have m1 := measurable_stop hη₁.1
  have m2 := measurable_stop hη₂.1
  have mmn := measurable_stop hmnG
  have mmx := measurable_stop hmxG
  have i1 := integrable_rv M hvW m1
  have i2 := integrable_rv M hvW m2
  have imn := integrable_rv M hvW mmn
  have imx := integrable_rv M hvW mmx
  -- lattice identities
  have hJ : J M M.v mx + J M M.v mn = J M M.v η₁ + J M M.v η₂ := J_max_min M hvW m1 m2
  have hI : (∫ ω in A, rv M M.v mx ω ∂M.P) + ∫ ω in A, rv M M.v mn ω ∂M.P =
      (∫ ω in A, rv M M.v η₁ ω ∂M.P) + ∫ ω in A, rv M M.v η₂ ω ∂M.P := by
    rw [← integral_add imx.integrableOn imn.integrableOn, ← integral_add i1.integrableOn i2.integrableOn]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact rv_max_min M M.v η₁ η₂ ω
  -- increasing differences: on `A` the payoff is increasing in the level
  have hmono : (∫ ω in A, rv M M.v η₂ ω ∂M.P) ≤ ∫ ω in A, rv M M.v mx ω ∂M.P := by
    refine setIntegral_mono_on i2.integrableOn imx.integrableOn hA fun ω hω => ?_
    have h1 : M.θ ω = 1 := hAθ hω
    have := (v_facts M.hv (le_max_right (η₁ ω) (η₂ ω))).1
    simp only [rv, StatePayoff.ind, h1, hmx]
    linarith
  have o1 := hη₁.2.2 mn hmnG hmnF
  have o2 := hη₂.2.2 mx hmxG hmxF
  have hgap : 0 ≤ (ε₁ - ε₂) * ((∫ ω in A, rv M M.v mx ω ∂M.P) - ∫ ω in A, rv M M.v η₂ ω ∂M.P) :=
    mul_nonneg (by linarith) (by linarith)
  have key1 : ospObj M A ε₁ η₁ ≤ ospObj M A ε₁ mn := by
    rw [ospObj_eq, ospObj_eq] at o2 ⊢
    linear_combination o2 + hgap - hJ + ε₁ * hI
  have key2 : ospObj M A ε₂ η₂ ≤ ospObj M A ε₂ mx := by
    rw [ospObj_eq, ospObj_eq] at o1 ⊢
    linear_combination o1 + hgap - hJ + ε₁ * hI
  exact ⟨⟨hmnG, hmnF, fun s' hs' hs'F => le_trans (hη₁.2.2 s' hs' hs'F) key1⟩,
    ⟨hmxG, hmxF, fun s' hs' hs'F => le_trans (hη₂.2.2 s' hs' hs'F) key2⟩⟩

lemma rd_pos {g : ℝ → ℝ} (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) (x : ℝ) :
    0 < rd g x := by
  have h := slope_le_rd hgc (show x - 1 < x by linarith)
  have : g (x - 1) < g x := hg (by linarith)
  have e : x - (x - 1) = 1 := by ring
  rw [e, mul_one] at h
  linarith

/-- **Lemma 1 (experimentation comparative static)** (p. 17). -/
theorem lemma1 {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {ℓ₁ ℓ₂ : Ω → L.Lvl} {a b : Ω → L.Lvl}
    (ha : IsOptOn M F.F u ℓ₁ ℓ₂ a) (hb : IsOptOn M F.F M.v ℓ₁ ℓ₂ b) :
    IsOptOn M F.F u ℓ₁ ℓ₂ (fun ω => max (a ω) (b ω)) ∧
      IsOptOn M F.F M.v ℓ₁ ℓ₂ (fun ω => min (a ω) (b ω)) := by
  classical
  haveI := M.isProb
  obtain ⟨g, hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have haF := ha.1
  have hbF := hb.1
  set p : Ω → L.Lvl := fun ω => max (a ω) (b ω) with hp
  set m : Ω → L.Lvl := fun ω => min (a ω) (b ω) with hm
  have hpF : IsStopLevel F.F p := isStopLevel_max haF hbF
  have hmF : IsStopLevel F.F m := isStopLevel_min haF hbF
  have hpfeas : ∀ᵐ ω ∂M.P, ℓ₁ ω ≤ p ω ∧ p ω ≤ ℓ₂ ω := by
    filter_upwards [ha.2.1, hb.2.1] with ω h1 h2
    exact ⟨le_trans h1.1 (le_max_left _ _), max_le h1.2 h2.2⟩
  have hmfeas : ∀ᵐ ω ∂M.P, ℓ₁ ω ≤ m ω ∧ m ω ≤ ℓ₂ ω := by
    filter_upwards [ha.2.1, hb.2.1] with ω h1 h2
    exact ⟨le_min h1.1 h2.1, le_trans (min_le_left _ _) h1.2⟩
  have ma := measurable_stop haF
  have mb := measurable_stop hbF
  have mp := measurable_stop hpF
  have mm := measurable_stop hmF
  have hPV : ∀ ℓ, IsStopLevel F.F ℓ → payVal M F.F M.v ℓ = J M M.v ℓ := fun ℓ h => payVal_eq M h hvW
  have hPU : ∀ ℓ, IsStopLevel F.F ℓ → payVal M F.F (M.v.comp g) ℓ = J M (M.v.comp g) ℓ :=
    fun ℓ h => payVal_eq M h huW
  have hlatV : J M M.v p + J M M.v m = J M M.v a + J M M.v b := J_max_min M hvW ma mb
  -- `b` is `V`-optimal, so the `V`-gain from `a` to `p` is nonnegative
  have hVgain : J M M.v a ≤ J M M.v p := by
    have := hb.2.2 m hmF hmfeas
    rw [hPV _ hmF, hPV _ hbF] at this
    linarith
  set Δ : Ω → ℝ := fun ω => rv M M.v p ω - rv M M.v a ω with hΔ
  have hΔint : Integrable Δ M.P := (integrable_rv M hvW mp).sub (integrable_rv M hvW ma)
  have hle𝓜 : stopSigma F.F a ≤ m0 := stopSigma_le _ _
  set D := M.P[Δ | stopSigma F.F a] with hD
  set Q : Set Ω := {ω | 0 < D ω} with hQ
  have hQm : MeasurableSet[stopSigma F.F a] Q :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hap : ∀ ω, a ω ≤ p ω := fun ω => le_max_left _ _
  set a' : Ω → L.Lvl := fun ω => if ω ∈ Q then p ω else a ω with ha'
  have ha'F : IsStopLevel F.F a' := isStopLevel_piece haF hpF hQm fun ω _ => hap ω
  have ha'feas : ∀ᵐ ω ∂M.P, ℓ₁ ω ≤ a' ω ∧ a' ω ≤ ℓ₂ ω := by
    filter_upwards [ha.2.1, hpfeas] with ω h1 h2
    by_cases hω : ω ∈ Q
    · simp only [ha', hω, if_true]; exact h2
    · simp only [ha', hω, if_false]; exact h1
  -- the multiplier `c = g'₊(v(1, a)) > 0`
  set c : Ω → ℝ := fun ω => rd g (M.v.good (a ω)) with hc_def
  have hcm : Measurable[stopSigma F.F a] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma haF) hvW.1)
  have hcpos : ∀ ω, 0 < c ω := fun ω => rd_pos hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, ‖c ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (hcpos ω)]
    exact rd_mono hgc (v_facts M.hv (show a ω ≤ topL from le_top' (a ω))).1
  set h : Ω → ℝ := Q.indicator c with hh_def
  have hhm : Measurable[stopSigma F.F a] h := hcm.indicator hQm
  have hhb : ∀ ω, ‖h ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [hh_def]
    by_cases hω : ω ∈ Q
    · rw [Set.indicator_of_mem hω]; exact hcb ω
    · rw [Set.indicator_of_notMem hω, norm_zero]; exact le_trans (norm_nonneg _) (hcb ω)
  have hpull : ∀ k : Ω → ℝ, Measurable[stopSigma F.F a] k →
      (∀ ω, ‖k ω‖ ≤ rd g (M.v.good topL)) →
      ∫ ω, k ω * Δ ω ∂M.P = ∫ ω, k ω * D ω ∂M.P := by
    intro k hk hkb
    have hkΔ : Integrable (fun ω => k ω * Δ ω) M.P :=
      hΔint.bdd_mul (hk.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hkb)
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F a) (μ := M.P)
      hk.stronglyMeasurable hkΔ hΔint
    rw [← integral_condExp hle𝓜 (f := fun ω => k ω * Δ ω)]
    exact integral_congr_ae (h1.mono fun ω h => h)
  have hhDint : Integrable (fun ω => h ω * D ω) M.P :=
    integrable_condExp.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hhΔint : Integrable (fun ω => h ω * Δ ω) M.P :=
    hΔint.bdd_mul (hhm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have hgain : ∀ ω, h ω * Δ ω ≤ rv M (M.v.comp g) a' ω - rv M (M.v.comp g) a ω := fun ω => by
    by_cases hω : ω ∈ Q
    · simp only [hh_def, Set.indicator_of_mem hω, hΔ, ha', hω, if_true, rv, hc_def]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hap ω)
    · have e : a' ω = a ω := by simp [ha', hω]
      rw [hh_def, Set.indicator_of_notMem hω, zero_mul]
      simp only [rv, e, sub_self, le_refl]
  -- `a` is `U`-optimal, so the `U`-gain to `a'` is nonpositive
  have hUle : J M (M.v.comp g) a' ≤ J M (M.v.comp g) a := by
    have := ha.2.2 a' ha'F ha'feas
    rwa [hPU _ ha'F, hPU _ haF] at this
  have hhD0 : ∫ ω, h ω * D ω ∂M.P ≤ 0 := by
    have i1 := integrable_rv M huW (measurable_stop ha'F)
    have i2 := integrable_rv M huW ma
    have e : J M (M.v.comp g) a' - J M (M.v.comp g) a =
        ∫ ω, (rv M (M.v.comp g) a' ω - rv M (M.v.comp g) a ω) ∂M.P := by
      unfold J; rw [integral_sub i1 i2]
    have h2 := integral_mono hhΔint (i1.sub i2) hgain
    simp only [Pi.sub_apply] at h2
    rw [← hpull h hhm hhb]
    linarith
  have hhDnn : 0 ≤ᵐ[M.P] fun ω => h ω * D ω := ae_of_all _ fun ω => by
    show 0 ≤ h ω * D ω
    by_cases hω : ω ∈ Q
    · rw [hh_def, Set.indicator_of_mem hω]
      exact mul_nonneg (hcpos ω).le (le_of_lt hω)
    · rw [hh_def, Set.indicator_of_notMem hω]; simp
  have hhD_ae : (fun ω => h ω * D ω) =ᵐ[M.P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hhDnn hhDint).1 (le_antisymm hhD0 (integral_nonneg_of_ae hhDnn))
  have hDle : ∀ᵐ ω ∂M.P, D ω ≤ 0 := by
    filter_upwards [hhD_ae] with ω hω
    by_contra hpos
    push Not at hpos
    have hωQ : ω ∈ Q := hpos
    simp only [Pi.zero_apply, hh_def, Set.indicator_of_mem hωQ] at hω
    exact (mul_pos (hcpos ω) hpos).ne' hω
  have hEΔ : ∫ ω, Δ ω ∂M.P = J M M.v p - J M M.v a := by
    unfold J; rw [integral_sub (integrable_rv M hvW mp) (integrable_rv M hvW ma)]
  have hED : ∫ ω, D ω ∂M.P = ∫ ω, Δ ω ∂M.P := integral_condExp hle𝓜
  have hDint : ∫ ω, D ω ∂M.P ≤ 0 := integral_nonpos_of_ae hDle
  have hVeq : J M M.v p = J M M.v a := le_antisymm (by linarith) hVgain
  -- `D = 0` a.e.
  have hD0 : D =ᵐ[M.P] 0 := by
    have hnn : 0 ≤ᵐ[M.P] fun ω => -D ω := hDle.mono fun ω h => by simp only [Pi.zero_apply]; linarith
    have hz : ∫ ω, -D ω ∂M.P = 0 := by rw [integral_neg]; linarith
    have := (integral_eq_zero_iff_of_nonneg_ae hnn integrable_condExp.neg).1 hz
    filter_upwards [this] with ω hω
    simp only [Pi.zero_apply] at hω ⊢; linarith
  refine ⟨⟨hpF, hpfeas, fun ℓ' hℓ' hℓ'feas => ?_⟩, ⟨hmF, hmfeas, fun ℓ' hℓ' hℓ'feas => ?_⟩⟩
  · -- `U`-optimality of `p`
    have h1 := ha.2.2 ℓ' hℓ' hℓ'feas
    rw [hPU _ hpF]
    refine le_trans h1 ?_
    rw [hPU _ haF]
    have hc1 : ∀ ω, ‖c ω‖ ≤ rd g (M.v.good topL) := hcb
    have hpc := hpull c hcm hc1
    have hcD : ∫ ω, c ω * D ω ∂M.P = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hD0] with ω hω
      simp only [Pi.zero_apply] at hω ⊢; rw [hω, mul_zero]
    have hcΔint : Integrable (fun ω => c ω * Δ ω) M.P :=
      hΔint.bdd_mul (hcm.mono hle𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hc1)
    have i1 := integrable_rv M huW mp
    have i2 := integrable_rv M huW ma
    have hg2 : ∀ ω, c ω * Δ ω ≤ rv M (M.v.comp g) p ω - rv M (M.v.comp g) a ω := fun ω => by
      simp only [hΔ, rv, hc_def]
      exact gain_pt M.hv hgc (M.θ_binary ω) (hap ω)
    have h2 := integral_mono hcΔint (i1.sub i2) hg2
    simp only [Pi.sub_apply] at h2
    have e : J M (M.v.comp g) p - J M (M.v.comp g) a =
        ∫ ω, (rv M (M.v.comp g) p ω - rv M (M.v.comp g) a ω) ∂M.P := by
      unfold J; rw [integral_sub i1 i2]
    linarith
  · -- `V`-optimality of `m`
    have h1 := hb.2.2 ℓ' hℓ' hℓ'feas
    rw [hPV _ hmF]
    refine le_trans h1 ?_
    rw [hPV _ hbF]
    linarith

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

/-- `min(ℓ, i)` is `F_i`-measurable. -/
lemma measurable_min_val {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel F ℓ)
    (i : L.Lvl) : Measurable[F i] (fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) := by
  suffices H : ∀ r : ℝ, MeasurableSet[F i] ((fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r) by
    letI : MeasurableSpace Ω := F i
    exact measurable_of_Iic H
  intro r
  have e : (fun ω => min ((ℓ ω : L.Lvl) : ℝ) (i : ℝ)) ⁻¹' Set.Iic r =
      {ω | ((ℓ ω : L.Lvl) : ℝ) ≤ min r i} ∪ {_ω | (i : ℝ) ≤ r} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, min_le_iff,
      le_min_iff]
    constructor
    · rintro (h | h)
      · by_cases hi : (i : ℝ) ≤ r
        · exact Or.inr hi
        · push Not at hi; exact Or.inl ⟨h, le_trans h hi.le⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h
  rw [e]
  exact (measurableSet_stop_real_le hℓ _ i (min_le_right _ _)).union (MeasurableSet.const _)

/-- If `A ∈ F_m` then `A ∩ {m ≤ p} ∈ F_p`. -/
lemma measurableSet_stopSigma_inter_le {F : Filtration L.Lvl m0} {m p : Ω → L.Lvl}
    (hm : IsStopLevel F m) (hp : IsStopLevel F p) {A : Set Ω}
    (hA : MeasurableSet[stopSigma F m] A) :
    MeasurableSet[stopSigma F p] (A ∩ {ω | m ω ≤ p ω}) := by
  refine measurableSet_stopSigma_of ?_ fun i => ?_
  · have h1 := (measurableSet_stopSigma_iff_aux hm hA).1
    have hmT : Measurable[⨆ t, F t] (fun ω => ((m ω : L.Lvl) : ℝ)) := by
      refine measurable_val_of_le fun r => ?_
      rcases stop_real_le m r with ⟨j, _, heq⟩ | heq
      · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hm j)
      · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
    have hpT : Measurable[⨆ t, F t] (fun ω => ((p ω : L.Lvl) : ℝ)) := by
      refine measurable_val_of_le fun r => ?_
      rcases stop_real_le p r with ⟨j, _, heq⟩ | heq
      · rw [heq]; exact le_iSup_F F j (measurableSet_stop_le hp j)
      · rw [heq]; exact @MeasurableSet.empty _ (⨆ t, F t)
    have hle' : MeasurableSet[⨆ t, F t] {ω | ((m ω : L.Lvl) : ℝ) ≤ ((p ω : L.Lvl) : ℝ)} := by
      letI : MeasurableSpace Ω := ⨆ t, F t
      exact measurableSet_le hmT hpT
    exact h1.inter hle'
  · have e : A ∩ {ω | m ω ≤ p ω} ∩ {ω | p ω ≤ i} =
        (A ∩ {ω | m ω ≤ i}) ∩ {ω | p ω ≤ i} ∩
          {ω | min ((m ω : L.Lvl) : ℝ) (i : ℝ) ≤ min ((p ω : L.Lvl) : ℝ) (i : ℝ)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hA, hmp⟩, hpi⟩
        have hmi : m ω ≤ i := le_trans hmp hpi
        refine ⟨⟨⟨hA, hmi⟩, hpi⟩, ?_⟩
        rw [min_eq_left ((lvl_le_iff _ _).1 hmi), min_eq_left ((lvl_le_iff _ _).1 hpi)]
        exact (lvl_le_iff _ _).1 hmp
      · rintro ⟨⟨⟨hA, hmi⟩, hpi⟩, h⟩
        rw [min_eq_left ((lvl_le_iff _ _).1 hmi), min_eq_left ((lvl_le_iff _ _).1 hpi)] at h
        exact ⟨⟨hA, (lvl_le_iff _ _).2 h⟩, hpi⟩
    rw [e]
    have hle' : MeasurableSet[F i]
        {ω | min ((m ω : L.Lvl) : ℝ) (i : ℝ) ≤ min ((p ω : L.Lvl) : ℝ) (i : ℝ)} := by
      have h1 := measurable_min_val hm i
      have h2 := measurable_min_val hp i
      letI : MeasurableSpace Ω := F i
      exact measurableSet_le h1 h2
    exact ((measurableSet_stopSigma_inter hm hA i).inter (measurableSet_stop_le hp i)).inter hle'

lemma integrable_of_bdd_meas {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f M.P := by
  haveI := M.isProb
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

lemma integrable_θ (M : Model Ω) : Integrable M.θ M.P := by
  haveI := M.isProb
  exact Integrable.of_bound M.θ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact θ_abs_le M ω)

/-- Tower property against a bounded `F_ℓ`-measurable weight. -/
lemma tower_weight (M : Model Ω) {F : Filtration L.Lvl m0} {ℓ : Ω → L.Lvl}
    {k : Ω → ℝ} (hk : Measurable[stopSigma F ℓ] k) {C : ℝ} (hkb : ∀ ω, |k ω| ≤ C) :
    ∫ ω, k ω * belief M F ℓ ω ∂M.P = ∫ ω, k ω * M.θ ω ∂M.P := by
  haveI := M.isProb
  have hm : stopSigma F ℓ ≤ m0 := stopSigma_le F ℓ
  have hθ := integrable_θ M
  have hkθ : Integrable (fun ω => k ω * M.θ ω) M.P :=
    hθ.bdd_mul (hk.mono hm le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hkb ω)
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F ℓ) (μ := M.P)
    hk.stronglyMeasurable hkθ hθ
  rw [← integral_condExp hm (f := fun ω => k ω * M.θ ω)]
  exact integral_congr_ae (h1.mono fun ω h => h.symm)

/-- `E[W(µ_p, p) | F_m] = E[w(θ, p) | F_m]` when `m ≤ p` a.s. -/
lemma condExp_indRV_eq (M : Model Ω) {F : Filtration L.Lvl m0} {m p : Ω → L.Lvl}
    (hm : IsStopLevel F m) (hp : IsStopLevel F p) (hle : ∀ᵐ ω ∂M.P, m ω ≤ p ω)
    {w : StatePayoff} (hw : ContW L w) :
    M.P[indRV M F w p | stopSigma F m] =ᵐ[M.P] M.P[rv M w p | stopSigma F m] := by
  haveI := M.isProb
  have h𝓜 : stopSigma F m ≤ m0 := stopSigma_le F m
  have hP : stopSigma F p ≤ m0 := stopSigma_le F p
  have hI1 : Integrable (indRV M F w p) M.P := integrable_ind_belief M hp hw
  have hI2 : Integrable (rv M w p) M.P := integrable_rv M hw (measurable_stop hp)
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  set h : Ω → ℝ := fun ω => w.good (p ω) - w.bad (p ω) with hh
  have hhm : Measurable[stopSigma F p] h :=
    (measurable_comp_lvl (measurable_stopSigma hp) hw.1).sub
      (measurable_comp_lvl (measurable_stopSigma hp) hw.2)
  have hhb : ∀ ω, |h ω| ≤ Ca + Cb := fun ω =>
    le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hdiff : ∀ ω, indRV M F w p ω - rv M w p ω = h ω * belief M F p ω - h ω * M.θ ω := by
    intro ω; simp only [indRV, rv, hh]; rw [ind_eq, ind_eq]; ring
  -- the difference has zero conditional expectation
  have hzero : (0 : Ω → ℝ) =ᵐ[M.P] M.P[indRV M F w p - rv M w p | stopSigma F m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝓜 (hI1.sub hI2)
      (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_) aestronglyMeasurable_const
    simp only [Pi.zero_apply, integral_zero]
    set A' := A ∩ {ω | m ω ≤ p ω} with hA'
    have hA'm : MeasurableSet[stopSigma F p] A' := measurableSet_stopSigma_inter_le hm hp hA
    have hAA' : A =ᵐ[M.P] A' := by
      filter_upwards [hle] with ω hω
      simp only [hA', eq_iff_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
    rw [setIntegral_congr_set hAA']
    simp only [Pi.sub_apply]
    simp_rw [hdiff]
    have hk : Measurable[stopSigma F p] (A'.indicator h) := hhm.indicator hA'm
    have hkb : ∀ ω, |A'.indicator h ω| ≤ Ca + Cb := fun ω => by
      by_cases hω : ω ∈ A'
      · rw [Set.indicator_of_mem hω]; exact hhb ω
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_trans (abs_nonneg _) (hhb ω)
    have t := tower_weight M (F := F) (ℓ := p) hk hkb
    have hint1 : Integrable (fun ω => h ω * belief M F p ω) M.P :=
      integrable_condExp.bdd_mul ((hhm.mono hP le_rfl).aestronglyMeasurable)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hhb ω)
    have hint2 : Integrable (fun ω => h ω * M.θ ω) M.P :=
      (integrable_θ M).bdd_mul ((hhm.mono hP le_rfl).aestronglyMeasurable)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hhb ω)
    rw [integral_sub hint1.integrableOn hint2.integrableOn]
    have hA'm0 : MeasurableSet A' := hP _ hA'm
    rw [← integral_indicator hA'm0, ← integral_indicator hA'm0]
    have e1 : A'.indicator (fun ω => h ω * belief M F p ω) =
        fun ω => A'.indicator h ω * belief M F p ω := by
      ext ω; by_cases hω : ω ∈ A' <;> simp [hω]
    have e2 : A'.indicator (fun ω => h ω * M.θ ω) = fun ω => A'.indicator h ω * M.θ ω := by
      ext ω; by_cases hω : ω ∈ A' <;> simp [hω]
    rw [e1, e2, t, sub_self]
  have hsub := condExp_sub (m := stopSigma F m) hI1 hI2
  filter_upwards [hzero, hsub] with ω h0 hs
  simp only [Pi.sub_apply, Pi.zero_apply] at hs h0
  linarith

/-- `W(µ_m, m) = E[w(θ, m) | F_m]`. -/
lemma indRV_eq_condExp (M : Model Ω) {F : Filtration L.Lvl m0} {m : Ω → L.Lvl}
    (hm : IsStopLevel F m) {w : StatePayoff} (hw : ContW L w) :
    indRV M F w m =ᵐ[M.P] M.P[rv M w m | stopSigma F m] := by
  haveI := M.isProb
  have h𝓜 : stopSigma F m ≤ m0 := stopSigma_le F m
  obtain ⟨Ca, hCa⟩ := exists_bound _ hw.1
  obtain ⟨Cb, hCb⟩ := exists_bound _ hw.2
  have hlm := measurable_stopSigma hm
  have ham := measurable_comp_lvl hlm hw.1
  have hbm := measurable_comp_lvl hlm hw.2
  set h : Ω → ℝ := fun ω => w.good (m ω) - w.bad (m ω) with hh
  have hhm : Measurable[stopSigma F m] h := ham.sub hbm
  have hhb : ∀ ω, ‖h ω‖ ≤ Ca + Cb := fun ω => by
    rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add (hCa _) (hCb _))
  have hbI : Integrable (fun ω => w.bad (m ω)) M.P :=
    integrable_of_bdd_meas (hbm.mono h𝓜 le_rfl) Cb fun ω => hCb _
  have hhθ : Integrable (fun ω => h ω * M.θ ω) M.P :=
    (integrable_θ M).bdd_mul (hhm.mono h𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hhb)
  have erv : rv M w m = (fun ω => w.bad (m ω)) + fun ω => h ω * M.θ ω := by
    ext ω; simp only [rv, hh, Pi.add_apply]; rw [ind_eq]; ring
  rw [erv]
  have h1 := condExp_add (m := stopSigma F m) hbI hhθ
  have h2 : M.P[fun ω => w.bad (m ω) | stopSigma F m] = fun ω => w.bad (m ω) :=
    condExp_of_stronglyMeasurable h𝓜 hbm.stronglyMeasurable hbI
  have h3 := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F m) (μ := M.P)
    hhm.stronglyMeasurable hhθ (integrable_θ M)
  filter_upwards [h1, h3] with ω e1 e3
  rw [e1, Pi.add_apply, h2]
  rw [show M.P[fun ω => h ω * M.θ ω | stopSigma F m] ω = (h * M.P[M.θ | stopSigma F m]) ω from e3]
  simp only [indRV, belief, Pi.mul_apply, hh]
  rw [ind_eq]; ring

/-- **Lemma 2** (p. 48). -/
theorem lemma2 {S : Setting M L} (F : Learning S) {u : StatePayoff} (hu : u ∈ AgentPrefs M.v)
    {ℓm ℓp : Ω → L.Lvl} (hm : IsStopLevel F.F ℓm) (hp : IsStopLevel F.F ℓp)
    (hle : ∀ᵐ ω ∂M.P, ℓm ω ≤ ℓp ω) :
    (∀ᵐ ω ∂M.P, indRV M F.F M.v ℓm ω ≤ M.P[indRV M F.F M.v ℓp | stopSigma F.F ℓm] ω →
      indRV M F.F u ℓm ω ≤ M.P[indRV M F.F u ℓp | stopSigma F.F ℓm] ω) ∧
    (∀ᵐ ω ∂M.P, indRV M F.F M.v ℓm ω < M.P[indRV M F.F M.v ℓp | stopSigma F.F ℓm] ω →
      indRV M F.F u ℓm ω < M.P[indRV M F.F u ℓp | stopSigma F.F ℓm] ω) := by
  haveI := M.isProb
  obtain ⟨g, hgm, hgc, rfl⟩ := hu
  have hvW := contW_of_principal L M.hv
  have huW := contW_comp L hvW (continuous_of_convex hgc)
  have h𝓜 : stopSigma F.F ℓm ≤ m0 := stopSigma_le F.F ℓm
  set c : Ω → ℝ := fun ω => rd g (M.v.good (ℓm ω)) with hc_def
  have hcm : Measurable[stopSigma F.F ℓm] c :=
    (rd_mono hgc).measurable.comp (measurable_comp_lvl (measurable_stopSigma hm) hvW.1)
  have hcpos : ∀ ω, 0 < c ω := fun ω => rd_pos hgm hgc _
  set topL : L.Lvl := ⟨L.top, top_mem L⟩
  have hcb : ∀ ω, ‖c ω‖ ≤ rd g (M.v.good topL) := fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (hcpos ω)]
    exact rd_mono hgc (v_facts M.hv (show ℓm ω ≤ topL from le_top' (ℓm ω))).1
  have ivp := integrable_rv M hvW (measurable_stop hp)
  have ivm := integrable_rv M hvW (measurable_stop hm)
  have iup := integrable_rv M huW (measurable_stop hp)
  have ium := integrable_rv M huW (measurable_stop hm)
  set ΔV : Ω → ℝ := rv M M.v ℓp - rv M M.v ℓm with hΔV
  set ΔU : Ω → ℝ := rv M (M.v.comp g) ℓp - rv M (M.v.comp g) ℓm with hΔU
  have hcΔ : Integrable (c * ΔV) M.P :=
    (ivp.sub ivm).bdd_mul (hcm.mono h𝓜 le_rfl).aestronglyMeasurable (ae_of_all _ hcb)
  -- conditional gains
  have gV : M.P[indRV M F.F M.v ℓp | stopSigma F.F ℓm] - indRV M F.F M.v ℓm =ᵐ[M.P] M.P[ΔV | stopSigma F.F ℓm] := by
    filter_upwards [condExp_indRV_eq M hm hp hle hvW, indRV_eq_condExp M hm hvW,
      condExp_sub (m := stopSigma F.F ℓm) ivp ivm] with ω e1 e2 e3
    simp only [Pi.sub_apply]; rw [e1, e2, hΔV, e3, Pi.sub_apply]
  have gU : M.P[indRV M F.F (M.v.comp g) ℓp | stopSigma F.F ℓm] - indRV M F.F (M.v.comp g) ℓm =ᵐ[M.P]
      M.P[ΔU | stopSigma F.F ℓm] := by
    filter_upwards [condExp_indRV_eq M hm hp hle huW, indRV_eq_condExp M hm huW,
      condExp_sub (m := stopSigma F.F ℓm) iup ium] with ω e1 e2 e3
    simp only [Pi.sub_apply]; rw [e1, e2, hΔU, e3, Pi.sub_apply]
  have hmono : M.P[c * ΔV | stopSigma F.F ℓm] ≤ᵐ[M.P] M.P[ΔU | stopSigma F.F ℓm] := by
    refine condExp_mono hcΔ (iup.sub ium) ?_
    filter_upwards [hle] with ω hω
    simp only [Pi.mul_apply, hΔV, hΔU, Pi.sub_apply, rv, hc_def]
    exact gain_pt M.hv hgc (M.θ_binary ω) hω
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := stopSigma F.F ℓm) (μ := M.P)
    hcm.stronglyMeasurable hcΔ (ivp.sub ivm)
  have key : ∀ᵐ ω ∂M.P, c ω * (M.P[indRV M F.F M.v ℓp | stopSigma F.F ℓm] ω - indRV M F.F M.v ℓm ω) ≤
      M.P[indRV M F.F (M.v.comp g) ℓp | stopSigma F.F ℓm] ω - indRV M F.F (M.v.comp g) ℓm ω := by
    filter_upwards [gV, gU, hmono, hpull] with ω e1 e2 e3 e4
    simp only [Pi.sub_apply] at e1 e2
    rw [e1, e2]
    simp only [Pi.mul_apply] at e4
    rw [← e4]; exact e3
  refine ⟨?_, ?_⟩
  · filter_upwards [key] with ω hk h
    have : 0 ≤ c ω * (M.P[indRV M F.F M.v ℓp | stopSigma F.F ℓm] ω - indRV M F.F M.v ℓm ω) :=
      mul_nonneg (hcpos ω).le (by linarith)
    linarith
  · filter_upwards [key] with ω hk h
    have : 0 < c ω * (M.P[indRV M F.F M.v ℓp | stopSigma F.F ℓm] ω - indRV M F.F M.v ℓm ω) :=
      mul_pos (hcpos ω) (by linarith)
    linarith

end Aux

end RobustTechReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RobustTechReg

namespace Aux

variable {L : TechSpace}
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {M : Model Ω}

lemma J_tendsto_ae (M : Model Ω) {w : StatePayoff} (hw : ContW L w) {ℓs : ℕ → Ω → L.Lvl}
    {ℓ : Ω → L.Lvl} (hmeas : ∀ n, Measurable (ℓs n))
    (hlim : ∀ᵐ ω ∂M.P, Tendsto (fun n => ((ℓs n ω : L.Lvl) : ℝ)) atTop (𝓝 (ℓ ω : ℝ))) :
    Tendsto (fun n => J M w (ℓs n)) atTop (𝓝 (J M w ℓ)) := by
  haveI := M.isProb
  obtain ⟨C, hC⟩ := rv_bound M hw
  unfold J
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (measurable_rv M hw (hmeas n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ ω) ?_
  filter_upwards [hlim] with ω hω
  have h1 : Tendsto (fun n => ℓs n ω) atTop (𝓝 (ℓ ω)) := tendsto_subtype_rng.mpr hω
  unfold rv StatePayoff.ind
  have ha := (hw.1.tendsto (ℓ ω)).comp h1
  have hb := (hw.2.tendsto (ℓ ω)).comp h1
  exact (tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hb)

/-- **Lemma 6** (p. 62; Online Appendix I.1). -/
theorem lemma6 {S : Setting M L} {ℓbar : Ω → L.Lvl} (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) {A : Set Ω} (hA : MeasurableSet A)
    (hAθ : A ⊆ {ω | M.θ ω = 1}) {ℓ₀ : Ω → L.Lvl}
    (hℓ₀le : ∀ᵐ ω ∂M.P, ℓ₀ ω ≤ ℓbar ω) {ε : ℕ → ℝ} (hεanti : Antitone ε)
    (hεlim : Tendsto ε atTop (𝓝 0)) {s : ℕ → Ω → L.Lvl}
    (hs : ∀ n, IsLatestOSP S A (ε n) ℓ₀ (s n)) :
    (∀ n, ∀ᵐ ω ∂M.P, s n ω ≤ s (n + 1) ω) ∧
      ∀ᵐ ω ∂M.P, Tendsto (fun n => ((s n ω : L.Lvl) : ℝ)) atTop (𝓝 ((ℓbar ω : L.Lvl) : ℝ)) := by
  haveI := M.isProb
  have hvW := contW_of_principal L M.hv
  -- monotonicity
  have hmono : ∀ n, ∀ᵐ ω ∂M.P, s n ω ≤ s (n + 1) ω := by
    intro n
    rcases lt_or_eq_of_le (hεanti (Nat.le_succ n)) with hlt | heq
    · have h := (lemma13 hA hAθ hlt (hs n).1 (hs (n + 1)).1).2
      filter_upwards [(hs (n + 1)).2 _ h] with ω hω
      exact le_trans (le_max_left _ _) hω
    · have h : SolvesOSP S A (ε (n + 1)) ℓ₀ (s n) := by rw [heq]; exact (hs n).1
      exact (hs (n + 1)).2 _ h
  refine ⟨hmono, ?_⟩
  have hall : ∀ᵐ ω ∂M.P, ∀ n, s n ω ≤ s (n + 1) ω := ae_all_iff.2 hmono
  set t : Ω → L.Lvl := lsup s with ht
  have htG : IsStopLevel S.G t := isStopLevel_lsup fun n => (hs n).1.1
  have hconv : ∀ᵐ ω ∂M.P, Tendsto (fun n => ((s n ω : L.Lvl) : ℝ)) atTop (𝓝 (t ω : ℝ)) := by
    filter_upwards [hall] with ω hω
    rw [ht, lsup_val]
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (lvl_le_iff _ _).1 (hω n))
      (bddAbove_range_lvl _)
  have hJ := J_tendsto_ae M hvW (fun n => measurable_stop (hs n).1.1) hconv
  -- the perturbation vanishes
  obtain ⟨C, hC⟩ := rv_bound M hvW
  have hIb : ∀ ℓ : Ω → L.Lvl, |∫ ω in A, rv M M.v ℓ ω ∂M.P| ≤ |C| := by
    intro ℓ
    have := norm_setIntegral_le_of_norm_le_const (μ := M.P) (s := A) (f := rv M M.v ℓ)
      (measure_lt_top _ _) (fun ω _ => by rw [Real.norm_eq_abs]; exact le_trans (hC _ ω) (le_abs_self C))
    rw [Real.norm_eq_abs] at this
    have hP : M.P.real A ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have h0 : 0 ≤ M.P.real A := measureReal_nonneg
    nlinarith [abs_nonneg C]
  have hpert : ∀ ℓs : ℕ → Ω → L.Lvl,
      Tendsto (fun n => ε n * ∫ ω in A, rv M M.v (ℓs n) ω ∂M.P) atTop (𝓝 0) := by
    intro ℓs
    refine squeeze_zero_norm (a := fun n => |ε n| * |C|) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hIb _) (abs_nonneg _)
    · have := (hεlim.abs).mul_const |C|
      simpa using this
  have hineq : ∀ n, J M M.v ℓbar - ε n * ∫ ω in A, rv M M.v ℓbar ω ∂M.P ≤
      J M M.v (s n) - ε n * ∫ ω in A, rv M M.v (s n) ω ∂M.P := by
    intro n
    have := (hs n).1.2.2 ℓbar hℓbar.1.1 hℓ₀le
    rwa [ospObj_eq, ospObj_eq] at this
  have hlim1 := (tendsto_const_nhds (x := J M M.v ℓbar)).sub (hpert fun _ => ℓbar)
  have hlim2 := hJ.sub (hpert s)
  rw [sub_zero] at hlim1 hlim2
  have hJt : J M M.v ℓbar ≤ J M M.v t := le_of_tendsto_of_tendsto' hlim1 hlim2 hineq
  have hopt : IsPrincipalOpt S t := by
    refine ⟨htG, fun ℓ' h => ?_⟩
    have := hℓbar.1.2 ℓ' h
    rw [payVal_eq M h hvW, payVal_eq M hℓbar.1.1 hvW] at this
    rw [payVal_eq M h hvW, payVal_eq M htG hvW]
    linarith
  have heq := huniq t ℓbar hopt hℓbar.1
  filter_upwards [hconv, heq] with ω h1 h2
  rw [← h2]; exact h1

end Aux

end RobustTechReg

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) (A : Set Ω) (hA : MeasurableSet A)
    (hAθ : A ⊆ {ω | M.θ ω = 1}) (ℓ₀ : Ω → L.Lvl) (hℓ₀ : IsStopLevel S.G ℓ₀)
    (hℓ₀le : ∀ᵐ ω ∂M.P, ℓ₀ ω ≤ ℓbar ω) (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n) (hεanti : Antitone ε)
    (hεlim : Tendsto ε atTop (𝓝 0)) (s : ℕ → Ω → L.Lvl)
    (hs : ∀ n, IsLatestOSP S A (ε n) ℓ₀ (s n)) :
    (∀ n, ∀ᵐ ω ∂M.P, s n ω ≤ s (n + 1) ω) ∧
      ∀ᵐ ω ∂M.P, Tendsto (fun n => ((s n ω : L.Lvl) : ℝ)) atTop (𝓝 ((ℓbar ω : L.Lvl) : ℝ)) :=
  Aux.lemma6 hℓbar huniq hA hAθ hℓ₀le hεanti hεlim hs
