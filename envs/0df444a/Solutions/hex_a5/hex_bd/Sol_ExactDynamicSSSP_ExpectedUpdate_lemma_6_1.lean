-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:54:13.3137+00:00
-- url     : https://prove2.me/submissions/fff0adc7-1c42-4d20-a10b-27ef8dc3aadd

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L61Aux

variable {n : ℕ}

instance instMSOptArc : MeasurableSpace (Option (Fin n × Fin n)) := ⊤
instance instDMSOptArc : DiscreteMeasurableSpace (Option (Fin n × Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

section Generic
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem meas_cf {Δ : Type*} [MeasurableSpace Δ]
    [Countable Δ] [MeasurableSingletonClass Δ] (F : Δ → Y) {g : X → Δ} (hg : Measurable g) :
    Measurable (fun x => F (g x)) :=
  (measurable_of_countable F).comp hg

theorem meas_joint {Q Δ : Type*} [MeasurableSpace Q] [MeasurableSpace Δ]
    [Countable Δ] [MeasurableSingletonClass Δ] (F : Δ → Q → Y)
    (hF : ∀ b, Measurable (F b)) {q : X → Q} {b : X → Δ} (hq : Measurable q)
    (hb : Measurable b) : Measurable (fun x => F (b x) (q x)) := by
  have : Measurable (fun p : Q × Δ => F p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hF b)
  exact this.comp (hq.prodMk hb)

theorem meas_fibers {Δ : Type*} [MeasurableSpace Δ] [Countable Δ] [MeasurableSingletonClass Δ]
    (f : X → Δ) (hf : Measurable f) (F : X → Y)
    (h : ∀ b, ∃ g : X → Y, Measurable g ∧ ∀ a, f a = b → F a = g a) : Measurable F := by
  choose g hg hgF using h
  have : F = fun a => g (f a) a := funext fun a => hgF _ a rfl
  rw [this]
  have : Measurable (fun p : X × Δ => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hg b)
  exact this.comp (measurable_id.prodMk hf)

theorem meas_update_pi {ι : Type*} [DecidableEq ι] {β : Type*} [MeasurableSpace β]
    {f : X → ι → β} {g : X → β} (hf : Measurable f) (hg : Measurable g) (i : ι) :
    Measurable (fun x => Function.update (f x) i (g x)) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hg
  · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp hf

end Generic

/-- The finite set from which step `k` picks its arc. -/
def Tk (k : UpdKind) (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  match k with
  | .insert => offDiagPairs n \ S
  | _ => S

/-- The new sample of step `k` when arc `a` is picked. -/
def stepNew (k : UpdKind) (S : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ)
    (a : Fin n × Fin n) (ν : ℝ) : Sample n :=
  match k with
  | .delete => (S.erase a, w)
  | .insert => (insert a S, Function.update w a ν)
  | .resample => (S, Function.update w a ν)

theorem step_arc (k : UpdKind) (g : Sample n) (ν U : ℝ) :
    (stepSample k g ν U).2.2 = pick (Tk k g.1) U := by
  cases k <;> simp only [stepSample, Tk] <;> split <;> simp_all

theorem step_fst_some (k : UpdKind) (g : Sample n) (ν U : ℝ) (a : Fin n × Fin n)
    (h : pick (Tk k g.1) U = some a) : (stepSample k g ν U).1 = stepNew k g.1 g.2 a ν := by
  cases k <;> simp only [Tk] at h <;> simp [stepSample, stepNew, h]

theorem step_fst_none (k : UpdKind) (g : Sample n) (ν U : ℝ)
    (h : pick (Tk k g.1) U = none) : (stepSample k g ν U).1 = g := by
  cases k <;> simp only [Tk] at h <;> simp [stepSample, h]

abbrev XS (n : ℕ) := Sample n × ℝ × ℝ

theorem meas_pick : Measurable (fun p : Finset (Fin n × Fin n) × ℝ => pick p.1 p.2) := by
  refine meas_joint (fun (S : Finset (Fin n × Fin n)) (U : ℝ) => pick S U) (fun S => ?_)
    measurable_snd measurable_fst
  unfold pick
  exact meas_cf (fun k : ℕ => S.toList[k]?)
    (Nat.measurable_floor.comp (measurable_id.mul_const _))

theorem meas_arc (k : UpdKind) :
    Measurable (fun x : XS n => (stepSample k x.1 x.2.1 x.2.2).2.2) := by
  simp only [step_arc]
  exact meas_pick.comp ((meas_cf (Tk k) measurable_fst.fst).prodMk measurable_snd.snd)

theorem meas_stepNew (k : UpdKind) (a : Fin n × Fin n) :
    Measurable (fun x : Finset (Fin n × Fin n) × (Fin n × Fin n → ℝ) × ℝ =>
      stepNew k x.1 x.2.1 a x.2.2) := by
  refine meas_joint (fun S (p : (Fin n × Fin n → ℝ) × ℝ) => stepNew k S p.1 a p.2)
    (fun S => ?_) measurable_snd measurable_fst
  cases k
  · exact measurable_const.prodMk measurable_fst
  · exact measurable_const.prodMk (meas_update_pi measurable_fst measurable_snd a)
  · exact measurable_const.prodMk (meas_update_pi measurable_fst measurable_snd a)

theorem meas_step (k : UpdKind) :
    Measurable (fun x : XS n => (stepSample k x.1 x.2.1 x.2.2).1) := by
  have hp : Measurable (fun x : XS n => pick (Tk k x.1.1) x.2.2) :=
    meas_pick.comp ((meas_cf (Tk k) measurable_fst.fst).prodMk measurable_snd.snd)
  refine meas_fibers _ hp _ (fun b => ?_)
  cases b with
  | none => exact ⟨fun x => x.1, measurable_fst, fun x h => step_fst_none k _ _ _ h⟩
  | some a =>
    exact ⟨fun x => stepNew k x.1.1 x.1.2 a x.2.1,
      (meas_stepNew k a).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
        measurable_snd.fst)), fun x h => step_fst_some k _ _ _ a h⟩

/-! ## Uniform laws -/

instance instFinUnif (c : ℝ) : IsFiniteMeasure (unifIco c) := by
  unfold unifIco; infer_instance

instance instFinGnm (C : ℝ) (m : ℕ) : IsFiniteMeasure (gnm n C m) := by
  unfold gnm; infer_instance

instance instFinProc (C : ℝ) (m₀ H : ℕ) : IsFiniteMeasure (procMeasure n C m₀ H) := by
  unfold procMeasure; infer_instance

theorem unifIco_apply (c : ℝ) (X : Set ℝ) :
    unifIco c X = (ENNReal.ofReal c)⁻¹ * volume (Set.Ico 0 c ∩ X) := by
  rw [unifIco, cond_apply measurableSet_Ico, Real.volume_Ico, sub_zero]

theorem unifIco_prob {c : ℝ} (hc : 0 < c) : IsProbabilityMeasure (unifIco c) :=
  cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ico, hc]) (by simp [Real.volume_Ico])

theorem pick_some_iff (T : Finset (Fin n × Fin n)) (U : ℝ) (i : ℕ) (hi : i < T.toList.length) :
    pick T U = some (T.toList[i]) ↔ ⌊U * T.card⌋₊ = i := by
  unfold pick
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨h, he⟩; exact (List.Nodup.getElem_inj_iff (Finset.nodup_toList T)).1 he
  · rintro rfl; exact ⟨hi, rfl⟩

theorem pick_spec (T : Finset (Fin n × Fin n)) (hT : T.Nonempty) (U : ℝ)
    (hU : U ∈ Set.Ico (0 : ℝ) 1) : ∃ a ∈ T, pick T U = some a := by
  have hk : 0 < T.card := Finset.card_pos.2 hT
  have hlt : ⌊U * T.card⌋₊ < T.toList.length := by
    rw [Finset.length_toList]
    have h0 : 0 ≤ U * T.card := mul_nonneg hU.1 (Nat.cast_nonneg _)
    rw [Nat.floor_lt h0]
    have : (0 : ℝ) < T.card := by exact_mod_cast hk
    nlinarith [hU.2]
  refine ⟨T.toList[⌊U * T.card⌋₊], Finset.mem_toList.1 (List.getElem_mem _), ?_⟩
  unfold pick
  exact List.getElem?_eq_getElem hlt

theorem meas_pick_set (T : Finset (Fin n × Fin n)) (a : Fin n × Fin n) :
    MeasurableSet {U : ℝ | pick T U = some a} :=
  (meas_pick.comp (measurable_const.prodMk measurable_id) :
    Measurable (fun U : ℝ => pick T U)) (MeasurableSet.of_discrete (s := {some a}))

theorem unif1_pick (T : Finset (Fin n × Fin n)) (a : Fin n × Fin n) (ha : a ∈ T) :
    unifIco 1 {U : ℝ | pick T U = some a} = (T.card : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 ha)
  have hk : 0 < T.card := Finset.card_pos.2 ⟨_, ha⟩
  have hkR : (0 : ℝ) < T.card := by exact_mod_cast hk
  have hik : i < T.card := by rwa [Finset.length_toList] at hi
  have hset : Set.Ico (0 : ℝ) 1 ∩ {U : ℝ | pick T U = some T.toList[i]} =
      Set.Ico ((i : ℝ) / T.card) (((i : ℝ) + 1) / T.card) := by
    ext U
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq, pick_some_iff T U i hi]
    constructor
    · rintro ⟨⟨h0, h1⟩, hf⟩
      rw [Nat.floor_eq_iff (mul_nonneg h0 hkR.le)] at hf
      rw [div_le_iff₀ hkR, lt_div_iff₀ hkR]
      exact hf
    · rintro ⟨h0, h1⟩
      rw [div_le_iff₀ hkR] at h0
      rw [lt_div_iff₀ hkR] at h1
      have hU0 : 0 ≤ U := by
        by_contra hneg
        push Not at hneg
        have : U * T.card < 0 := mul_neg_of_neg_of_pos hneg hkR
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith
      refine ⟨⟨hU0, ?_⟩, (Nat.floor_eq_iff (mul_nonneg hU0 hkR.le)).2 ⟨h0, h1⟩⟩
      have : ((i : ℝ) + 1) ≤ T.card := by exact_mod_cast hik
      nlinarith
  rw [unifIco_apply, hset, Real.volume_Ico, ENNReal.ofReal_one, inv_one, one_mul]
  rw [← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hkR,
    ENNReal.ofReal_natCast]

/-- Integral of a function of the pick against `U[0,1)`. -/
theorem lintegral_pick (T : Finset (Fin n × Fin n)) (hT : T.Nonempty) (F : ℝ → ℝ≥0∞)
    (g : Fin n × Fin n → ℝ≥0∞) (hF : ∀ U a, pick T U = some a → F U = g a) :
    ∫⁻ U, F U ∂(unifIco 1) = (T.card : ℝ≥0∞)⁻¹ * ∑ a ∈ T, g a := by
  have hae : F =ᵐ[unifIco 1] fun U => ∑ a ∈ T, {U : ℝ | pick T U = some a}.indicator
      (fun _ => g a) U := by
    filter_upwards [ae_cond_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := (0 : ℝ))
      (b := 1))] with U hU
    obtain ⟨b, hb, hpb⟩ := pick_spec T hT U hU
    rw [hF U b hpb]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hpb, Option.some.injEq]
    rw [Finset.sum_ite_eq T b (fun a => g a)]
    simp [hb]
  rw [lintegral_congr_ae hae, lintegral_finsetSum _ (fun a _ =>
    (measurable_const.indicator (meas_pick_set T a)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [lintegral_indicator_const (meas_pick_set T a), unif1_pick T a ha, mul_comm]

/-! ## The law `gnm` -/

theorem arcSets_eq (m : ℕ) :
    arcSetsOfSize n m = ↑((offDiagPairs n).powersetCard m) := by
  ext S; simp [arcSetsOfSize, Finset.mem_powersetCard]

theorem card_offDiag : (offDiagPairs n).card = numPairs n := by
  simp [offDiagPairs, numPairs, Finset.offDiag_card, Nat.mul_sub_one]

theorem lintegral_uO (m : ℕ) (f : Finset (Fin n × Fin n) → ℝ≥0∞) :
    ∫⁻ S, f S ∂uniformOn (arcSetsOfSize n m) =
      ((numPairs n).choose m : ℝ≥0∞)⁻¹ * ∑ S ∈ (offDiagPairs n).powersetCard m, f S := by
  rw [arcSets_eq, uniformOn, ProbabilityTheory.cond, lintegral_smul_measure, lintegral_finset,
    Measure.count_apply_finset, Finset.card_powersetCard, card_offDiag]
  simp

theorem gnm_apply (C : ℝ) (m : ℕ) (B : Set (Sample n)) (hB : MeasurableSet B) :
    gnm n C m B = ((numPairs n).choose m : ℝ≥0∞)⁻¹ *
      ∑ S ∈ (offDiagPairs n).powersetCard m,
        (Measure.pi fun _ : Fin n × Fin n => unifIco C) (Prod.mk S ⁻¹' B) := by
  rw [gnm, Measure.prod_apply hB, lintegral_uO]

theorem map_update (C : ℝ) [IsProbabilityMeasure (unifIco C)] (a : Fin n × Fin n) :
    ((Measure.pi fun _ : Fin n × Fin n => unifIco C).prod (unifIco C)).map
      (fun p => Function.update p.1 a p.2) = Measure.pi fun _ => unifIco C := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have : (fun p : (Fin n × Fin n → ℝ) × ℝ => Function.update p.1 a p.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi (Function.update s a Set.univ)) ×ˢ s a := by
    ext ⟨w, ν⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h a⟩
      by_cases hi : i = a
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = a
      · subst hi; simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  rw [this, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => unifIco C (s i)) (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun i => unifIco C (Function.update s a Set.univ i))
      (Finset.mem_univ a)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]; congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem update_measure (C : ℝ) [IsProbabilityMeasure (unifIco C)] (a : Fin n × Fin n)
    (W : Set (Fin n × Fin n → ℝ)) (hW : MeasurableSet W) :
    ((Measure.pi fun _ : Fin n × Fin n => unifIco C).prod (unifIco C))
      {p | Function.update p.1 a p.2 ∈ W} = (Measure.pi fun _ => unifIco C) W := by
  conv_rhs => rw [← map_update C a]
  rw [Measure.map_apply measurable_update' hW]; rfl

/-- The measure of the new-sample event of one step, for a fixed picked arc. -/
theorem stepNew_measure (C : ℝ) [IsProbabilityMeasure (unifIco C)] (k : UpdKind)
    (S : Finset (Fin n × Fin n)) (a : Fin n × Fin n) (B : Set (Sample n))
    (hB : MeasurableSet B) :
    ((Measure.pi fun _ : Fin n × Fin n => unifIco C).prod (unifIco C))
      {p | stepNew k S p.1 a p.2 ∈ B} =
      (Measure.pi fun _ => unifIco C) (Prod.mk (stepNew k S 0 a 0).1 ⁻¹' B) := by
  cases k
  · have : {p : (Fin n × Fin n → ℝ) × ℝ | stepNew .delete S p.1 a p.2 ∈ B} =
        (Prod.mk (S.erase a) ⁻¹' B) ×ˢ Set.univ := by
      ext p; simp [stepNew]
    rw [this, Measure.prod_prod, measure_univ, mul_one]; rfl
  · exact update_measure C a _ (measurable_prodMk_left hB)
  · exact update_measure C a _ (measurable_prodMk_left hB)

/-! ## Integrals against `Q_m = gnm m ⊗ (U[0,C) ⊗ U[0,1))` -/

theorem Q_apply (C : ℝ) (m : ℕ) (E : Set (XS n)) (hE : MeasurableSet E) :
    ((gnm n C m).prod ((unifIco C).prod (unifIco 1))) E =
      ((numPairs n).choose m : ℝ≥0∞)⁻¹ * ∑ S ∈ (offDiagPairs n).powersetCard m,
        ∫⁻ w, ∫⁻ U, unifIco C {ν | ((S, w), (ν, U)) ∈ E} ∂unifIco 1
          ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) := by
  rw [Measure.prod_apply hE, gnm, lintegral_prod _ (measurable_measure_prodMk_left hE).aemeasurable,
    lintegral_uO]
  congr 1
  refine Finset.sum_congr rfl (fun S _ => lintegral_congr (fun w => ?_))
  rw [Measure.prod_apply_symm (measurable_prodMk_left hE)]
  rfl

theorem Q_pick (C : ℝ) (m : ℕ) (E : Set (XS n)) (hE : MeasurableSet E)
    (T : Finset (Fin n × Fin n) → Finset (Fin n × Fin n))
    (hT : ∀ S ∈ (offDiagPairs n).powersetCard m, (T S).Nonempty)
    (E' : Finset (Fin n × Fin n) → Fin n × Fin n → Set ((Fin n × Fin n → ℝ) × ℝ))
    (hE' : ∀ S a, MeasurableSet (E' S a))
    (hiff : ∀ S ∈ (offDiagPairs n).powersetCard m, ∀ w ν U a, pick (T S) U = some a →
      (((S, w), (ν, U)) ∈ E ↔ (w, ν) ∈ E' S a)) :
    ((gnm n C m).prod ((unifIco C).prod (unifIco 1))) E =
      ((numPairs n).choose m : ℝ≥0∞)⁻¹ * ∑ S ∈ (offDiagPairs n).powersetCard m,
        ((T S).card : ℝ≥0∞)⁻¹ * ∑ a ∈ T S,
          ((Measure.pi fun _ : Fin n × Fin n => unifIco C).prod (unifIco C)) (E' S a) := by
  rw [Q_apply C m E hE]
  congr 1
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have h1 : ∀ w, ∫⁻ U, unifIco C {ν | ((S, w), (ν, U)) ∈ E} ∂unifIco 1 =
      ((T S).card : ℝ≥0∞)⁻¹ * ∑ a ∈ T S, unifIco C (Prod.mk w ⁻¹' E' S a) := by
    intro w
    refine lintegral_pick (T S) (hT S hS) _ _ (fun U a ha => ?_)
    congr 1
    ext ν
    exact hiff S hS w ν U a ha
  simp_rw [h1]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun a _ =>
    measurable_measure_prodMk_left (hE' S a)))]
  congr 1
  rw [lintegral_finsetSum _ (fun a _ => measurable_measure_prodMk_left (hE' S a))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Measure.prod_apply (hE' S a)]

/-! ## Double counting -/

theorem dc (m : ℕ) (F : Finset (Fin n × Fin n) → Fin n × Fin n → ℝ≥0∞) :
    ∑ S ∈ (offDiagPairs n).powersetCard m, ∑ a ∈ offDiagPairs n \ S, F (insert a S) a =
      ∑ S ∈ (offDiagPairs n).powersetCard (m + 1), ∑ a ∈ S, F S a := by
  set D := offDiagPairs n
  have hbij : ∀ a ∈ D, ∑ S ∈ (D.powersetCard m).filter (fun S => a ∉ S), F (insert a S) a =
      ∑ S ∈ (D.powersetCard (m + 1)).filter (fun S => a ∈ S), F S a := by
    intro a ha
    refine Finset.sum_nbij' (insert a) (fun S => S.erase a) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨⟨Finset.insert_subset ha hS.1.1, by rw [Finset.card_insert_of_notMem hS.2, hS.1.2]⟩,
        Finset.mem_insert_self _ _⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨⟨(Finset.erase_subset _ _).trans hS.1.1, by
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]; rfl⟩, Finset.notMem_erase _ _⟩
    · intro S hS
      simp only [Finset.mem_filter] at hS
      exact Finset.erase_insert hS.2
    · intro S hS
      simp only [Finset.mem_filter] at hS
      exact Finset.insert_erase hS.2
    · intro S _; rfl
  calc ∑ S ∈ D.powersetCard m, ∑ a ∈ D \ S, F (insert a S) a
      = ∑ S ∈ D.powersetCard m, ∑ a ∈ D, if a ∉ S then F (insert a S) a else 0 := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    _ = ∑ a ∈ D, ∑ S ∈ D.powersetCard m, if a ∉ S then F (insert a S) a else 0 :=
        Finset.sum_comm
    _ = ∑ a ∈ D, ∑ S ∈ (D.powersetCard (m + 1)).filter (fun S => a ∈ S), F S a := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← Finset.sum_filter]; exact hbij a ha
    _ = ∑ a ∈ D, ∑ S ∈ D.powersetCard (m + 1), if a ∈ S then F S a else 0 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_filter]
    _ = ∑ S ∈ D.powersetCard (m + 1), ∑ a ∈ D, if a ∈ S then F S a else 0 := Finset.sum_comm
    _ = ∑ S ∈ D.powersetCard (m + 1), ∑ a ∈ S, F S a := by
        refine Finset.sum_congr rfl (fun S hS => ?_)
        rw [← Finset.sum_filter]
        congr 1
        ext a
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro h; exact (Finset.mem_powersetCard.1 hS).1 h

theorem inv_helper (a b c d : ℕ) (h : a * b = c * d) (hd : d ≠ 0) (X : ℝ≥0∞) :
    (a : ℝ≥0∞)⁻¹ * ((b : ℝ≥0∞)⁻¹ * ((d : ℝ≥0∞) * X)) = (c : ℝ≥0∞)⁻¹ * X := by
  have h1 : (a : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ = (c : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      ← Nat.cast_mul, ← Nat.cast_mul, h]
  rw [← mul_assoc, ← mul_assoc, h1, mul_assoc _ _ (d : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast hd) (ENNReal.natCast_ne_top _), mul_one]

theorem inv_helper2 (a b c d : ℕ) (h : a * b = c * d) :
    (a : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ = (c : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Nat.cast_mul, ← Nat.cast_mul, h]

theorem card_sdiff_P {m : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ∈ (offDiagPairs n).powersetCard m) : (offDiagPairs n \ S).card = numPairs n - m := by
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.card_sdiff_of_subset hS.1, hS.2, card_offDiag]

/-! ## One step of the process -/

/-- `Q_m = 𝒢_{n,m} ⊗ U[0,C) ⊗ U[0,1)`. -/
noncomputable def Q (n : ℕ) (C : ℝ) (m : ℕ) : Measure (XS n) :=
  (gnm n C m).prod ((unifIco C).prod (unifIco 1))

def newCount (k : UpdKind) (m : ℕ) : ℕ :=
  match k with
  | .delete => m - 1
  | .insert => m + 1
  | .resample => m

theorem meas_E'_step (k : UpdKind) (S : Finset (Fin n × Fin n)) (a : Fin n × Fin n)
    (B : Set (Sample n)) (hB : MeasurableSet B) :
    MeasurableSet {p : (Fin n × Fin n → ℝ) × ℝ | stepNew k S p.1 a p.2 ∈ B} :=
  ((meas_stepNew k a).comp (measurable_const.prodMk measurable_id :
    Measurable (fun p : (Fin n × Fin n → ℝ) × ℝ => (S, p)))) hB

theorem Tk_nonempty (k : UpdKind) (m : ℕ)
    (hk : (k = .insert → m < numPairs n) ∧ (k ≠ .insert → 0 < m))
    (S : Finset (Fin n × Fin n)) (hS : S ∈ (offDiagPairs n).powersetCard m) :
    (Tk k S).Nonempty := by
  have hc := (Finset.mem_powersetCard.1 hS).2
  cases k
  · exact Finset.card_pos.1 (by simp only [Tk]; rw [hc]; exact hk.2 (by decide))
  · rw [← Finset.card_pos]; simp only [Tk]; rw [card_sdiff_P hS]; have := hk.1 rfl; omega
  · exact Finset.card_pos.1 (by simp only [Tk]; rw [hc]; exact hk.2 (by decide))

theorem core_a (C : ℝ) [IsProbabilityMeasure (unifIco C)] (k : UpdKind) (m : ℕ)
    (hm : m ≤ numPairs n) (hk : (k = .insert → m < numPairs n) ∧ (k ≠ .insert → 0 < m)) :
    (Q n C m).map (fun x : XS n => (stepSample k x.1 x.2.1 x.2.2).1) =
      gnm n C (newCount k m) := by
  ext B hB
  rw [Measure.map_apply (meas_step k) hB, gnm_apply C _ B hB, Q,
    Q_pick C m _ (meas_step k hB) (Tk k) (Tk_nonempty k m hk)
      (fun S a => {p | stepNew k S p.1 a p.2 ∈ B}) (fun S a => meas_E'_step k S a B hB)
      (fun S _ w ν U a ha => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [step_fst_some k (S, w) ν U a ha])]
  simp_rw [stepNew_measure C k _ _ B hB]
  set f : Finset (Fin n × Fin n) → ℝ≥0∞ :=
    fun S' => (Measure.pi fun _ : Fin n × Fin n => unifIco C) (Prod.mk S' ⁻¹' B) with hf
  cases k with
  | delete =>
    obtain ⟨m₁, rfl⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by have := hk.2 (by decide); omega⟩
    have e1 : ∀ S ∈ (offDiagPairs n).powersetCard (m₁ + 1),
        ((Tk .delete S).card : ℝ≥0∞)⁻¹ * ∑ a ∈ Tk .delete S, f (stepNew .delete S 0 a 0).1 =
        ((m₁ + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a ∈ S, f (S.erase a) := by
      intro S hS
      simp only [Tk, stepNew]
      rw [(Finset.mem_powersetCard.1 hS).2]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    have e2 := dc m₁ (fun S a => f (S.erase a))
    rw [← e2]
    have e3 : ∀ S ∈ (offDiagPairs n).powersetCard m₁,
        ∑ a ∈ offDiagPairs n \ S, f ((insert a S).erase a) =
          ((numPairs n - m₁ : ℕ) : ℝ≥0∞) * f S := by
      intro S hS
      rw [Finset.sum_congr rfl (fun a ha => by
        rw [Finset.erase_insert (Finset.mem_sdiff.1 ha).2]), Finset.sum_const, card_sdiff_P hS,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl e3, ← Finset.mul_sum]
    simp only [newCount, Nat.add_sub_cancel]
    exact inv_helper _ _ _ _ (Nat.choose_succ_right_eq _ _) (by omega) _
  | insert =>
    have e1 : ∀ S ∈ (offDiagPairs n).powersetCard m,
        ((Tk .insert S).card : ℝ≥0∞)⁻¹ * ∑ a ∈ Tk .insert S, f (stepNew .insert S 0 a 0).1 =
        ((numPairs n - m : ℕ) : ℝ≥0∞)⁻¹ * ∑ a ∈ offDiagPairs n \ S, f (insert a S) := by
      intro S hS
      simp only [Tk, stepNew]
      rw [card_sdiff_P hS]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, dc m (fun S _ => f S)]
    have e3 : ∀ S ∈ (offDiagPairs n).powersetCard (m + 1), ∑ a ∈ S, f S =
        ((m + 1 : ℕ) : ℝ≥0∞) * f S := by
      intro S hS
      rw [Finset.sum_const, (Finset.mem_powersetCard.1 hS).2, nsmul_eq_mul]
    rw [Finset.sum_congr rfl e3, ← Finset.mul_sum]
    simp only [newCount]
    exact inv_helper _ _ _ _ (Nat.choose_succ_right_eq _ _).symm (by omega) _
  | resample =>
    have hm0 := hk.2 (by decide)
    have e1 : ∀ S ∈ (offDiagPairs n).powersetCard m,
        ((Tk .resample S).card : ℝ≥0∞)⁻¹ * ∑ a ∈ Tk .resample S, f (stepNew .resample S 0 a 0).1 =
        f S := by
      intro S hS
      simp only [Tk, stepNew]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel
        (by rw [(Finset.mem_powersetCard.1 hS).2]; exact_mod_cast hm0.ne')
        (ENNReal.natCast_ne_top _), one_mul]
    rw [Finset.sum_congr rfl e1]
    rfl

theorem core_b (C : ℝ) [IsProbabilityMeasure (unifIco C)] (m : ℕ) (hm : m < numPairs n)
    (B : Set (Sample n)) (hB : MeasurableSet B) (a0 : Fin n × Fin n) :
    Q n C m {x | (stepSample .insert x.1 x.2.1 x.2.2).1 ∈ B ∧
        (stepSample .insert x.1 x.2.1 x.2.2).2.2 = some a0} =
      ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * gnm n C (m + 1) (B ∩ {g | a0 ∈ g.1}) := by
  have hE : MeasurableSet {x : XS n | (stepSample .insert x.1 x.2.1 x.2.2).1 ∈ B ∧
      (stepSample .insert x.1 x.2.1 x.2.2).2.2 = some a0} :=
    (meas_step .insert hB).inter ((meas_arc .insert) (MeasurableSet.of_discrete (s := {some a0})))
  have hA0 : MeasurableSet {g : Sample n | a0 ∈ g.1} :=
    measurable_fst (MeasurableSet.of_discrete (s := {S : Finset (Fin n × Fin n) | a0 ∈ S}))
  rw [gnm_apply C _ _ (hB.inter hA0), Q,
    Q_pick C m _ hE (Tk .insert) (Tk_nonempty .insert m ⟨fun _ => hm, fun h => absurd rfl h⟩)
      (fun S a => if a = a0 then {p | stepNew .insert S p.1 a p.2 ∈ B} else ∅)
      (fun S a => by split_ifs; exacts [meas_E'_step _ S a B hB, MeasurableSet.empty])
      (fun S _ w ν U a ha => by
        simp only [Set.mem_ofPred_eq]
        rw [step_fst_some .insert (S, w) ν U a ha, step_arc, ha]
        by_cases h : a = a0
        · subst h; simp
        · simp [h])]
  set f : Finset (Fin n × Fin n) → ℝ≥0∞ :=
    fun S' => (Measure.pi fun _ : Fin n × Fin n => unifIco C) (Prod.mk S' ⁻¹' B) with hf
  have e1 : ∀ S ∈ (offDiagPairs n).powersetCard m,
      ((Tk .insert S).card : ℝ≥0∞)⁻¹ * ∑ a ∈ Tk .insert S,
        ((Measure.pi fun _ : Fin n × Fin n => unifIco C).prod (unifIco C))
          (if a = a0 then {p | stepNew .insert S p.1 a p.2 ∈ B} else ∅) =
      ((numPairs n - m : ℕ) : ℝ≥0∞)⁻¹ * ∑ a ∈ offDiagPairs n \ S,
        (if a = a0 then f (insert a S) else 0) := by
    intro S hS
    simp only [Tk]
    rw [card_sdiff_P hS]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs
    · rw [stepNew_measure C .insert S a B hB]; rfl
    · simp
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, dc m (fun S a => if a = a0 then f S else 0)]
  have e2 : ∀ S ∈ (offDiagPairs n).powersetCard (m + 1),
      ∑ a ∈ S, (if a = a0 then f S else 0) =
        (Measure.pi fun _ : Fin n × Fin n => unifIco C) (Prod.mk S ⁻¹' (B ∩ {g | a0 ∈ g.1})) := by
    intro S _
    rw [Finset.sum_ite_eq']
    by_cases h : a0 ∈ S
    · simp only [h, if_true, hf]; congr 1; ext w; simp [h]
    · simp only [h, if_false]; symm
      convert measure_empty (μ := (Measure.pi fun _ : Fin n × Fin n => unifIco C)) using 2
      ext w; simp [h]
  rw [Finset.sum_congr rfl e2, ← mul_assoc, ← mul_assoc,
    inv_helper2 _ _ _ _ (Nat.choose_succ_right_eq (numPairs n) m).symm, mul_comm
      (((numPairs n).choose (m + 1) : ℕ) : ℝ≥0∞)⁻¹]

/-- Bookkeeping for the resampling statements. -/
theorem resample_algebra (m : ℕ) (hm : 0 < m) (S₀ : Finset (Fin n × Fin n))
    (a0 : Fin n × Fin n) (c : ℝ≥0∞) :
    ((numPairs n).choose m : ℝ≥0∞)⁻¹ * ∑ S ∈ (offDiagPairs n).powersetCard m,
        ((S.card : ℝ≥0∞))⁻¹ * ∑ a ∈ S, (if S = S₀ ∧ a = a0 then c else 0) =
      (m : ℝ≥0∞)⁻¹ * (if a0 ∈ S₀ then 1 else 0) *
        (((numPairs n).choose m : ℝ≥0∞)⁻¹ * ∑ S ∈ (offDiagPairs n).powersetCard m,
          ((S.card : ℝ≥0∞))⁻¹ * ∑ a ∈ S, (if S = S₀ then c else 0)) := by
  by_cases h : S₀ ∈ (offDiagPairs n).powersetCard m
  · have hc := (Finset.mem_powersetCard.1 h).2
    rw [Finset.sum_eq_single_of_mem S₀ h (fun S _ hne => by simp [hne]),
      Finset.sum_eq_single_of_mem S₀ h (fun S _ hne => by simp [hne])]
    simp only [true_and, if_true, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, hc]
    have hm' : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
    rw [← mul_assoc (m : ℝ≥0∞)⁻¹ (m : ℝ≥0∞), ENNReal.inv_mul_cancel hm'
      (ENNReal.natCast_ne_top _), one_mul]
    split_ifs <;> ring
  · rw [Finset.sum_eq_zero (fun S hS => by
        have : S ≠ S₀ := fun e => h (e ▸ hS)
        simp [this]),
      Finset.sum_eq_zero (fun S hS => by
        have : S ≠ S₀ := fun e => h (e ▸ hS)
        simp [this])]
    simp

theorem core_c1 (C : ℝ) [IsProbabilityMeasure (unifIco C)] (m : ℕ) (hm : 0 < m)
    (S₀ : Finset (Fin n × Fin n)) (a0 : Fin n × Fin n) (W : Set (Fin n × Fin n → ℝ))
    (hW : MeasurableSet W) :
    Q n C m {x | x.1.1 = S₀ ∧ (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a0 ∧
        x.1.2 ∈ W} =
      (m : ℝ≥0∞)⁻¹ * (if a0 ∈ S₀ then 1 else 0) * Q n C m {x | x.1.1 = S₀ ∧ x.1.2 ∈ W} := by
  have hS0 : MeasurableSet {x : XS n | x.1.1 = S₀} :=
    measurable_fst.fst (MeasurableSet.singleton S₀)
  have hW' : MeasurableSet {x : XS n | x.1.2 ∈ W} := hW.preimage measurable_fst.snd
  have hA : MeasurableSet {x : XS n | (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a0} :=
    (meas_arc .resample) (MeasurableSet.of_discrete (s := {some a0}))
  have hT := Tk_nonempty (n := n) .resample m ⟨fun h => absurd h (by decide), fun _ => hm⟩
  have hE1 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧
      (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a0 ∧ x.1.2 ∈ W} :=
    hS0.inter (hA.inter hW')
  have hE2 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧ x.1.2 ∈ W} := hS0.inter hW'
  rw [Q, Q_pick C m _ hE1 (Tk .resample) hT
      (fun S a => if S = S₀ ∧ a = a0 then W ×ˢ Set.univ else ∅)
      (fun S a => by split_ifs; exacts [hW.prod MeasurableSet.univ, MeasurableSet.empty])
      (fun S _ w ν U a ha => by
        simp only [Set.mem_ofPred_eq]
        rw [step_arc, ha]
        by_cases h1 : S = S₀ <;> by_cases h2 : a = a0 <;> simp [h1, h2]),
    Q_pick C m _ hE2 (Tk .resample) hT
      (fun S a => if S = S₀ then W ×ˢ Set.univ else ∅)
      (fun S a => by split_ifs; exacts [hW.prod MeasurableSet.univ, MeasurableSet.empty])
      (fun S _ w ν U a ha => by
        simp only [Set.mem_ofPred_eq]
        by_cases h1 : S = S₀ <;> simp [h1])]
  simp only [Tk, apply_ite (fun s => ((Measure.pi fun _ : Fin n × Fin n => unifIco C).prod
    (unifIco C)) s), measure_empty, Measure.prod_prod, measure_univ, mul_one]
  exact resample_algebra m hm S₀ a0 _

theorem core_c2 (C : ℝ) [IsProbabilityMeasure (unifIco C)] (m : ℕ) (hm : 0 < m)
    (S₀ : Finset (Fin n × Fin n)) (a0 : Fin n × Fin n) (W : Set (Fin n × Fin n → ℝ))
    (hW : MeasurableSet W) :
    Q n C m {x | x.1.1 = S₀ ∧ (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a0 ∧
        (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} =
      (m : ℝ≥0∞)⁻¹ * (if a0 ∈ S₀ then 1 else 0) *
        Q n C m {x | x.1.1 = S₀ ∧ (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} := by
  have hS0 : MeasurableSet {x : XS n | x.1.1 = S₀} :=
    measurable_fst.fst (MeasurableSet.singleton S₀)
  have hW' : MeasurableSet {x : XS n | (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} :=
    hW.preimage (meas_step .resample).snd
  have hA : MeasurableSet {x : XS n | (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a0} :=
    (meas_arc .resample) (MeasurableSet.of_discrete (s := {some a0}))
  have hT := Tk_nonempty (n := n) .resample m ⟨fun h => absurd h (by decide), fun _ => hm⟩
  have hU : ∀ a, MeasurableSet {p : (Fin n × Fin n → ℝ) × ℝ | Function.update p.1 a p.2 ∈ W} :=
    fun a => measurable_update' hW
  have hE1 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧
      (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a0 ∧
        (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} :=
    hS0.inter (hA.inter hW')
  have hE2 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧
      (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} := hS0.inter hW'
  rw [Q, Q_pick C m _ hE1 (Tk .resample) hT
      (fun S a => if S = S₀ ∧ a = a0 then {p | Function.update p.1 a p.2 ∈ W} else ∅)
      (fun S a => by split_ifs; exacts [hU a, MeasurableSet.empty])
      (fun S _ w ν U a ha => by
        simp only [Set.mem_ofPred_eq]
        rw [step_arc, ha, step_fst_some .resample (S, w) ν U a ha]
        by_cases h1 : S = S₀ <;> by_cases h2 : a = a0 <;> simp [h1, h2, stepNew]),
    Q_pick C m _ hE2 (Tk .resample) hT
      (fun S a => if S = S₀ then {p | Function.update p.1 a p.2 ∈ W} else ∅)
      (fun S a => by split_ifs; exacts [hU a, MeasurableSet.empty])
      (fun S _ w ν U a ha => by
        simp only [Set.mem_ofPred_eq]
        rw [step_fst_some .resample (S, w) ν U a ha]
        by_cases h1 : S = S₀ <;> simp [h1, stepNew])]
  simp only [Tk, apply_ite (fun s => ((Measure.pi fun _ : Fin n × Fin n => unifIco C).prod
    (unifIco C)) s), measure_empty, update_measure C _ W hW]
  exact resample_algebra m hm S₀ a0 _

/-! ## The sample process -/

noncomputable def sp (ops : ℕ → UpdKind) {H : ℕ} (ω : Omega n H) : ℕ → Sample n
  | 0 => ω.1
  | t + 1 => if h : t < H then
      (stepSample (ops t) (sp ops ω t) (ω.2.1 ⟨t, h⟩) (ω.2.2 ⟨t, h⟩)).1 else sp ops ω t

theorem sp_succ (ops : ℕ → UpdKind) {H : ℕ} (ω : Omega n H) (t : ℕ) (h : t < H) :
    sp ops ω (t + 1) = (stepSample (ops t) (sp ops ω t) (ω.2.1 ⟨t, h⟩) (ω.2.2 ⟨t, h⟩)).1 := by
  rw [sp, dif_pos h]

theorem sp_succ_of_ge (ops : ℕ → UpdKind) {H : ℕ} (ω : Omega n H) (t : ℕ) (h : ¬ t < H) :
    sp ops ω (t + 1) = sp ops ω t := by
  rw [sp, dif_neg h]

theorem procState_fst (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) (ω : Omega n H) :
    ∀ t, (procState s ops H ω t).1 = sp ops ω t
  | 0 => rfl
  | t + 1 => by
    have ih := procState_fst s ops H ω t
    by_cases h : t < H
    · rw [sp_succ ops ω t h, ← ih]
      simp only [procState, dif_pos h]
    · rw [sp_succ_of_ge ops ω t h, ← ih]
      simp only [procState, dif_neg h]

theorem procArc_eq (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) (ω : Omega n H) (t : ℕ)
    (h : t < H) : procArc s ops H ω t =
      (stepSample (ops t) (sp ops ω t) (ω.2.1 ⟨t, h⟩) (ω.2.2 ⟨t, h⟩)).2.2 := by
  simp only [procArc, dif_pos h, procState_fst]

noncomputable def Zt (ops : ℕ → UpdKind) {H : ℕ} (t : ℕ) (h : t < H) (ω : Omega n H) : XS n :=
  (sp ops ω t, ω.2.1 ⟨t, h⟩, ω.2.2 ⟨t, h⟩)

theorem meas_sp (ops : ℕ → UpdKind) (H : ℕ) :
    ∀ t, Measurable (fun ω : Omega n H => sp ops ω t)
  | 0 => measurable_fst
  | t + 1 => by
    by_cases h : t < H
    · have e : (fun ω : Omega n H => sp ops ω (t + 1)) =
          (fun x : XS n => (stepSample (ops t) x.1 x.2.1 x.2.2).1) ∘ Zt ops t h := by
        funext ω; rw [sp_succ ops ω t h]; rfl
      rw [e]
      exact (meas_step _).comp ((meas_sp ops H t).prodMk
        (((measurable_pi_apply _).comp measurable_snd.fst).prodMk
          ((measurable_pi_apply _).comp measurable_snd.snd)))
    · have e : (fun ω : Omega n H => sp ops ω (t + 1)) = fun ω => sp ops ω t := by
        funext ω; rw [sp_succ_of_ge ops ω t h]
      rw [e]; exact meas_sp ops H t

theorem meas_Zt (ops : ℕ → UpdKind) {H : ℕ} (t : ℕ) (h : t < H) :
    Measurable (Zt (n := n) ops t h) :=
  (meas_sp ops H t).prodMk (((measurable_pi_apply _).comp measurable_snd.fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd.snd))

/-! ## Splitting off the last update -/

def Pr {H : ℕ} (ω : Omega n (H + 1)) : Omega n H := (ω.1, Fin.init ω.2.1, Fin.init ω.2.2)

def Spl {H : ℕ} (ω : Omega n (H + 1)) : Omega n H × (ℝ × ℝ) :=
  (Pr ω, (ω.2.1 (Fin.last H), ω.2.2 (Fin.last H)))

theorem sp_Pr (ops : ℕ → UpdKind) {H : ℕ} (ω : Omega n (H + 1)) :
    ∀ i ≤ H, sp ops ω i = sp ops (Pr ω) i
  | 0, _ => rfl
  | i + 1, hi => by
    have hiH : i < H := hi
    have hiH1 : i < H + 1 := by omega
    rw [sp_succ ops ω i hiH1, sp_succ ops (Pr ω) i hiH, sp_Pr ops ω i (by omega)]
    rfl

section Rearr
variable {A B C' D E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C']
  [MeasurableSpace D] [MeasurableSpace E]

theorem mp_comm4 (μB : Measure B) (μC : Measure C') (μD : Measure D) (μE : Measure E)
    [SFinite μB] [SFinite μC] [SFinite μD] [SFinite μE] :
    MeasurePreserving (fun x : (B × C') × (D × E) => ((x.1.2, x.2.2), (x.1.1, x.2.1)))
      ((μB.prod μC).prod (μD.prod μE)) ((μC.prod μE).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μB μC (μD.prod μE)
  have h2 := (MeasurePreserving.id μB).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μC μD μE))
  have h3 := (MeasurePreserving.id μB).prod
    ((Measure.measurePreserving_swap (μ := μC) (ν := μD)).prod (MeasurePreserving.id μE))
  have h4 := (MeasurePreserving.id μB).prod (measurePreserving_prodAssoc μD μC μE)
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μB μD (μC.prod μE))
  have h6 := Measure.measurePreserving_swap (μ := μB.prod μD) (ν := μC.prod μE)
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

theorem mp_R (μA : Measure A) (μB : Measure B) (μC : Measure C') (μD : Measure D)
    (μE : Measure E) [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] [SFinite μE] :
    MeasurePreserving
      (fun x : A × ((B × C') × (D × E)) => ((x.1, (x.2.1.2, x.2.2.2)), (x.2.1.1, x.2.2.1)))
      (μA.prod ((μB.prod μC).prod (μD.prod μE))) ((μA.prod (μC.prod μE)).prod (μB.prod μD)) := by
  have g1 := (MeasurePreserving.id μA).prod (mp_comm4 μB μC μD μE)
  have g2 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μA (μC.prod μE) (μB.prod μD))
  exact g2.comp g1

end Rearr

theorem mp_Spl (C : ℝ) (m₀ H : ℕ) :
    MeasurePreserving (Spl (n := n) (H := H)) (procMeasure n C m₀ (H + 1))
      ((procMeasure n C m₀ H).prod ((unifIco C).prod (unifIco 1))) := by
  unfold procMeasure
  have hC := measurePreserving_piFinSuccAbove (fun _ : Fin (H + 1) => unifIco C) (Fin.last H)
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (H + 1) => unifIco 1) (Fin.last H)
  have hA := (MeasurePreserving.id (gnm n C m₀)).prod (hC.prod h1)
  have hR := mp_R (gnm n C m₀) (unifIco C) (Measure.pi fun _ : Fin H => unifIco C)
    (unifIco 1) (Measure.pi fun _ : Fin H => unifIco 1)
  convert hR.comp hA using 1
  funext ω
  simp [Spl, Pr, MeasurableEquiv.piFinSuccAbove_apply]

theorem map_Pr (C : ℝ) [IsProbabilityMeasure (unifIco C)] [IsProbabilityMeasure (unifIco 1)]
    (m₀ H : ℕ) :
    (procMeasure n C m₀ (H + 1)).map (Pr (H := H)) = procMeasure n C m₀ H := by
  have e : (Pr (n := n) (H := H)) = Prod.fst ∘ Spl := rfl
  rw [e, ← Measure.map_map measurable_fst (mp_Spl C m₀ H).measurable, (mp_Spl C m₀ H).map_eq,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem meas_Pr {H : ℕ} : Measurable (Pr (n := n) (H := H)) :=
  measurable_fst.comp (mp_Spl (n := n) 1 0 H).measurable

theorem marg (C : ℝ) [IsProbabilityMeasure (unifIco C)] [IsProbabilityMeasure (unifIco 1)]
    (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ) :
    ∀ H, t ≤ H → (procMeasure n C m₀ H).map (fun ω => sp ops ω t) =
      (procMeasure n C m₀ t).map (fun ω => sp ops ω t) := by
  intro H hH
  induction H, hH using Nat.le_induction with
  | base => rfl
  | succ H hH ih =>
    have e : (fun ω : Omega n (H + 1) => sp ops ω t) = (fun ω => sp ops ω t) ∘ Pr := by
      funext ω; exact sp_Pr ops ω t hH
    rw [e, ← Measure.map_map (meas_sp ops H t) meas_Pr, map_Pr, ih]

theorem indep (C : ℝ) [IsProbabilityMeasure (unifIco C)] [IsProbabilityMeasure (unifIco 1)]
    (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ) :
    ∀ H, t + 1 ≤ H → ∀ h : t < H, (procMeasure n C m₀ H).map (Zt ops t h) =
      ((procMeasure n C m₀ t).map (fun ω => sp ops ω t)).prod ((unifIco C).prod (unifIco 1)) := by
  intro H hH
  induction H, hH using Nat.le_induction with
  | base =>
    intro h
    have e : Zt (n := n) ops t h = (Prod.map (fun ω => sp ops ω t) id) ∘ Spl := by
      funext ω
      simp only [Zt, Function.comp_apply, Spl, Prod.map_apply, id]
      rw [sp_Pr ops ω t le_rfl]
      rfl
    rw [e, ← Measure.map_map ((meas_sp ops t t).prodMap measurable_id) (mp_Spl C m₀ t).measurable,
      (mp_Spl C m₀ t).map_eq, ← Measure.map_prod_map _ _ (meas_sp ops t t) measurable_id,
      Measure.map_id]
  | succ H hH ih =>
    intro h
    have hlt : t < H := hH
    have e : Zt (n := n) ops t h = Zt ops t hlt ∘ Pr := by
      funext ω
      simp only [Zt, Function.comp_apply]
      rw [sp_Pr ops ω t hlt.le]
      rfl
    rw [e, ← Measure.map_map (meas_Zt ops t hlt) meas_Pr, map_Pr, ih hlt]

/-! ## The law of the sample process -/

theorem edgeCount_succ (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ) :
    edgeCount m₀ ops (t + 1) = newCount (ops t) (edgeCount m₀ ops t) := by
  simp only [edgeCount]; cases ops t <;> rfl

theorem valid_mono {m₀ : ℕ} {ops : ℕ → UpdKind} {T T' : ℕ} (h : ValidOps n m₀ ops T)
    (hle : T' ≤ T) : ValidOps n m₀ ops T' :=
  ⟨h.1, fun t ht => h.2 t (by omega)⟩

theorem valid_le {m₀ : ℕ} {ops : ℕ → UpdKind} {T : ℕ} (h : ValidOps n m₀ ops T) :
    ∀ t ≤ T, edgeCount m₀ ops t ≤ numPairs n
  | 0, _ => h.1
  | t + 1, ht => by
    have ih := valid_le h t (by omega)
    have hv := h.2 t (by omega)
    rw [edgeCount_succ]
    cases hk : ops t
    · simp only [newCount]; omega
    · have := hv.1 hk; simp only [newCount]; omega
    · simp only [newCount]; omega

theorem valid_step {m₀ : ℕ} {ops : ℕ → UpdKind} {t : ℕ} (h : ValidOps n m₀ ops (t + 1)) :
    (ops t = .insert → edgeCount m₀ ops t < numPairs n) ∧
      (ops t ≠ .insert → 0 < edgeCount m₀ ops t) :=
  h.2 t (Nat.lt_succ_self t)

theorem law (C : ℝ) [IsProbabilityMeasure (unifIco C)] [IsProbabilityMeasure (unifIco 1)]
    (m₀ : ℕ) (ops : ℕ → UpdKind) :
    ∀ t, ValidOps n m₀ ops t →
      (procMeasure n C m₀ t).map (fun ω => sp ops ω t) = gnm n C (edgeCount m₀ ops t)
  | 0, _ => by
    have e : (fun ω : Omega n 0 => sp ops ω 0) = Prod.fst := rfl
    rw [e, procMeasure, Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  | t + 1, hv => by
    have ih := law C m₀ ops t (valid_mono hv (Nat.le_succ t))
    have h : t < t + 1 := Nat.lt_succ_self t
    have e : (fun ω : Omega n (t + 1) => sp ops ω (t + 1)) =
        (fun x : XS n => (stepSample (ops t) x.1 x.2.1 x.2.2).1) ∘ Zt ops t h := by
      funext ω; rw [sp_succ ops ω t h]; rfl
    rw [e, ← Measure.map_map (meas_step _) (meas_Zt ops t h),
      indep C m₀ ops t (t + 1) le_rfl h, marg C m₀ ops t t le_rfl, ih, edgeCount_succ]
    exact core_a C (ops t) _ (valid_le hv t (Nat.le_succ t)) (valid_step hv)

/-- The joint law of the state before step `t` and the step-`t` randomness. -/
theorem law_Zt (C : ℝ) [IsProbabilityMeasure (unifIco C)] [IsProbabilityMeasure (unifIco 1)]
    (m₀ : ℕ) (ops : ℕ → UpdKind) (H t : ℕ) (h : t < H) (hv : ValidOps n m₀ ops t) :
    (procMeasure n C m₀ H).map (Zt ops t h) = Q n C (edgeCount m₀ ops t) := by
  rw [indep C m₀ ops t H h h, law C m₀ ops t hv]; rfl

end ExactDynamicSSSP.ExpectedUpdate.L61Aux

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.L61Aux in
theorem solution {n : ℕ} (hn : 3 ≤ n) (C : ℝ) (hC : 0 < C) (s : Fin n) (m₀ : ℕ)
    (ops : ℕ → UpdKind) (H : ℕ) :
    (∀ t ≤ H, ValidOps n m₀ ops t →
      (procMeasure n C m₀ H).map (fun ω => (procState s ops H ω t).1) =
        gnm n C (edgeCount m₀ ops t)) ∧
    (∀ t < H, ValidOps n m₀ ops (t + 1) → ops t = .insert →
      ∀ B : Set (Sample n), MeasurableSet B → ∀ a : Fin n × Fin n,
        procMeasure n C m₀ H
            {ω | (procState s ops H ω (t + 1)).1 ∈ B ∧ procArc s ops H ω t = some a} =
          ((edgeCount m₀ ops t + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            gnm n C (edgeCount m₀ ops t + 1) (B ∩ {g | a ∈ g.1})) ∧
    (∀ t < H, ValidOps n m₀ ops (t + 1) → ops t = .resample →
      ∀ (S₀ : Finset (Fin n × Fin n)) (a : Fin n × Fin n) (W : Set (Fin n × Fin n → ℝ)),
        MeasurableSet W →
        procMeasure n C m₀ H
            {ω | (procState s ops H ω t).1.1 = S₀ ∧ procArc s ops H ω t = some a ∧
              (procState s ops H ω t).1.2 ∈ W} =
          (edgeCount m₀ ops t : ℝ≥0∞)⁻¹ * (if a ∈ S₀ then 1 else 0) *
            procMeasure n C m₀ H
              {ω | (procState s ops H ω t).1.1 = S₀ ∧ (procState s ops H ω t).1.2 ∈ W} ∧
        procMeasure n C m₀ H
            {ω | (procState s ops H ω t).1.1 = S₀ ∧ procArc s ops H ω t = some a ∧
              (procState s ops H ω (t + 1)).1.2 ∈ W} =
          (edgeCount m₀ ops t : ℝ≥0∞)⁻¹ * (if a ∈ S₀ then 1 else 0) *
            procMeasure n C m₀ H
              {ω | (procState s ops H ω t).1.1 = S₀ ∧ (procState s ops H ω (t + 1)).1.2 ∈ W}) := by
  have : IsProbabilityMeasure (unifIco C) := unifIco_prob hC
  have : IsProbabilityMeasure (unifIco 1) := unifIco_prob one_pos
  refine ⟨fun t ht hv => ?_, fun t ht hv hk B hB a => ?_, fun t ht hv hk S₀ a W hW => ?_⟩
  · have e : (fun ω : Omega n H => (procState s ops H ω t).1) = fun ω => sp ops ω t := by
      funext ω; exact procState_fst s ops H ω t
    rw [e, marg C m₀ ops t H ht, law C m₀ ops t hv]
  · have hE : MeasurableSet {x : XS n | (stepSample .insert x.1 x.2.1 x.2.2).1 ∈ B ∧
        (stepSample .insert x.1 x.2.1 x.2.2).2.2 = some a} :=
      (meas_step .insert hB).inter ((meas_arc .insert) (MeasurableSet.of_discrete (s := {some a})))
    have e : {ω : Omega n H | (procState s ops H ω (t + 1)).1 ∈ B ∧
        procArc s ops H ω t = some a} = Zt ops t ht ⁻¹' {x : XS n |
          (stepSample .insert x.1 x.2.1 x.2.2).1 ∈ B ∧
          (stepSample .insert x.1 x.2.1 x.2.2).2.2 = some a} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, procState_fst, sp_succ ops ω t ht,
        procArc_eq s ops H ω t ht, hk, Zt]
    rw [e, ← Measure.map_apply (meas_Zt ops t ht) hE,
      law_Zt C m₀ ops H t ht (valid_mono hv (Nat.le_succ t))]
    exact core_b C _ ((valid_step hv).1 hk) B hB a
  · have hm : 0 < edgeCount m₀ ops t := (valid_step hv).2 (by rw [hk]; decide)
    have hv' := valid_mono hv (Nat.le_succ t)
    have hS0 : MeasurableSet {x : XS n | x.1.1 = S₀} :=
      measurable_fst.fst (MeasurableSet.singleton S₀)
    have hA : MeasurableSet {x : XS n | (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a} :=
      (meas_arc .resample) (MeasurableSet.of_discrete (s := {some a}))
    have hW1 : MeasurableSet {x : XS n | x.1.2 ∈ W} := hW.preimage measurable_fst.snd
    have hW2 : MeasurableSet {x : XS n | (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} :=
      hW.preimage (meas_step .resample).snd
    have e1 : {ω : Omega n H | (procState s ops H ω t).1.1 = S₀ ∧ procArc s ops H ω t = some a ∧
        (procState s ops H ω t).1.2 ∈ W} = Zt ops t ht ⁻¹' {x : XS n | x.1.1 = S₀ ∧
          (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a ∧ x.1.2 ∈ W} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, procState_fst,
        procArc_eq s ops H ω t ht, hk, Zt]
    have e2 : {ω : Omega n H | (procState s ops H ω t).1.1 = S₀ ∧
        (procState s ops H ω t).1.2 ∈ W} = Zt ops t ht ⁻¹' {x : XS n | x.1.1 = S₀ ∧
          x.1.2 ∈ W} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, procState_fst, Zt]
    have e3 : {ω : Omega n H | (procState s ops H ω t).1.1 = S₀ ∧ procArc s ops H ω t = some a ∧
        (procState s ops H ω (t + 1)).1.2 ∈ W} = Zt ops t ht ⁻¹' {x : XS n | x.1.1 = S₀ ∧
          (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a ∧
          (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, procState_fst, sp_succ ops ω t ht,
        procArc_eq s ops H ω t ht, hk, Zt]
    have e4 : {ω : Omega n H | (procState s ops H ω t).1.1 = S₀ ∧
        (procState s ops H ω (t + 1)).1.2 ∈ W} = Zt ops t ht ⁻¹' {x : XS n | x.1.1 = S₀ ∧
          (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, procState_fst, sp_succ ops ω t ht, hk, Zt]
    have hE1 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧
        (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a ∧ x.1.2 ∈ W} :=
      hS0.inter (hA.inter hW1)
    have hE2 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧ x.1.2 ∈ W} := hS0.inter hW1
    have hE3 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧
        (stepSample .resample x.1 x.2.1 x.2.2).2.2 = some a ∧
          (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} := hS0.inter (hA.inter hW2)
    have hE4 : MeasurableSet {x : XS n | x.1.1 = S₀ ∧
        (stepSample .resample x.1 x.2.1 x.2.2).1.2 ∈ W} := hS0.inter hW2
    rw [e1, e2, e3, e4,
      ← Measure.map_apply (meas_Zt ops t ht) hE1,
      ← Measure.map_apply (meas_Zt ops t ht) hE2,
      ← Measure.map_apply (meas_Zt ops t ht) hE3,
      ← Measure.map_apply (meas_Zt ops t ht) hE4,
      law_Zt C m₀ ops H t ht hv']
    exact ⟨core_c1 C _ hm S₀ a W hW, core_c2 C _ hm S₀ a W hW⟩
