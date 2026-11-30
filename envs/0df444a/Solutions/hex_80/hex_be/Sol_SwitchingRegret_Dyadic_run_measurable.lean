-- Prove2me | solution 1 for SwitchingRegret.Dyadic.run_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:14:40.682951+00:00
-- url     : https://prove2.me/submissions/17646082-9a53-482c-be0b-c8db41decd9e

import Theorems.hex_11.hex_f2.Thm_SwitchingRegret_Dyadic_trajectory_measurable

open MeasureTheory

namespace SwitchingRegret.Dyadic.Meas2

instance finsetMS {ι : Type*} : MeasurableSpace (Finset ι) := ⊤

theorem meas_dep {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] {a : α → β} (ha : Measurable a)
    {h : β → α → γ} (hh : ∀ b, Measurable (h b)) : Measurable fun x => h (a x) x := by
  have : Measurable (fun p : α × β => h p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hh b)
  exact this.comp (measurable_id.prodMk ha)

theorem filter_meas {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (P : ι → α → Prop)
    {dec : ∀ x, DecidablePred fun i => P i x} (hP : ∀ i ∈ s, MeasurableSet {x | P i x}) :
    Measurable (fun x => s.filter (fun i => P i x)) := by
  classical
  intro B _
  have key : ∀ S ∈ s.powerset, MeasurableSet {x | s.filter (fun i => P i x) = S} := by
    intro S hS
    have : {x | s.filter (fun i => P i x) = S} = ⋂ i ∈ s, {x | P i x ↔ i ∈ S} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro h i hi
        rw [← h]; simp [hi]
      · intro h
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hp⟩; exact (h i hi).1 hp
        · intro hiS
          have hi := Finset.mem_powerset.1 hS hiS
          exact ⟨hi, (h i hi).2 hiS⟩
    rw [this]
    refine MeasurableSet.biInter (Finset.countable_toSet s) (fun i hi => ?_)
    by_cases hiS : i ∈ S
    · simpa [hiS] using hP i hi
    · have e : {x | P i x ↔ i ∈ S} = {x | P i x}ᶜ := by ext x; simp [hiS]
      rw [e]; exact (hP i hi).compl
  have : (fun x => s.filter (fun i => P i x)) ⁻¹' B =
      ⋃ S ∈ s.powerset.filter (fun S => S ∈ B), {x | s.filter (fun i => P i x) = S} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_powerset, exists_prop]
    constructor
    · intro hx; exact ⟨_, ⟨Finset.filter_subset _ _, hx⟩, rfl⟩
    · rintro ⟨S, ⟨_, hS⟩, rfl⟩; exact hS
  rw [this]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) (fun S hS => ?_)
  exact key S (Finset.mem_filter.1 hS).1

theorem sum_filter_meas {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (P : ι → α → Prop)
    {dec : ∀ x, DecidablePred fun i => P i x} (f : ι → α → ℝ)
    (hP : ∀ i ∈ s, MeasurableSet {x | P i x}) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x => ∑ i ∈ s.filter (fun i => P i x), f i x := by
  have : (fun x => ∑ i ∈ s.filter (fun i => P i x), f i x) =
      fun x => ∑ i ∈ s, if P i x then f i x else 0 := by
    funext x; rw [Finset.sum_filter]
  rw [this]
  exact Finset.measurable_sum _ (fun i hi => Measurable.ite (hP i hi) (hf i hi) measurable_const)


theorem sum_rand_meas {α ι : Type*} [MeasurableSpace α] [Fintype ι] (A : α → Finset ι)
    (f : ι → α → ℝ) (hA : ∀ i, MeasurableSet {x | i ∈ A x}) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => ∑ i ∈ A x, f i x := by
  classical
  have : (fun x => ∑ i ∈ A x, f i x) =
      fun x => ∑ i ∈ Finset.univ.filter (fun i => i ∈ A x), f i x := by
    funext x; congr 1; ext i; simp
  rw [this]
  exact sum_filter_meas _ _ f (fun i _ => hA i) (fun i _ => hf i)

/-- The measurable fields of a family of choices. -/
structure ChoiceMeas {α : Type*} [MeasurableSpace α] {K T : ℕ} (C : α → Choice K T) : Prop where
  p : ∀ i, Measurable fun x => (C x).p i
  q : ∀ i, Measurable fun x => (C x).state.q i
  x : ∀ J i, Measurable fun x => (C x).state.x J i
  rates : ∀ J, Measurable fun x => (C x).state.rates J
  credit : Measurable fun x => (C x).state.credit
  arm : Measurable fun x => (C x).arm
  main : Measurable fun x => (C x).main
  epoch : Measurable fun x => (C x).state.epoch
  active : ∀ J, MeasurableSet {x | J ∈ (C x).state.active}

theorem choiceMeas_of_traj {K T : ℕ} [NeZero K] {Θ : Type*} [MeasurableSpace Θ]
    (ell : LossTable K) (seeds : Θ → ℕ → EpochSeed T)
    (hs : ∀ e (k : SeedKey T), Measurable fun θ => seeds θ e k)
    (restart : Bool) (tau j t : ℕ) :
    ChoiceMeas (fun θ => trajectory ell (seeds θ) restart tau j t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    trajectory_measurable ell seeds hs restart tau j t
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem cont_choiceMeas {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau t : ℕ) :
    ChoiceMeas (fun xi : EpochSeed T => cont ell j tau xi t) :=
  choiceMeas_of_traj ell (fun xi _ => xi) (fun _ k => measurable_pi_apply k) false tau j t

theorem run_choiceMeas {K T : ℕ} [NeZero K] (ell : LossTable K) (t : ℕ) :
    ChoiceMeas (fun omega : RunSeed T => run ell omega t) :=
  choiceMeas_of_traj ell (fun (omega : RunSeed T) e => omega (timeKey T e))
    (fun e k => (measurable_pi_apply k).comp (measurable_pi_apply (timeKey T e))) true 1 1 t

section
variable {α : Type*} [MeasurableSpace α] {K T : ℕ} {C : α → Choice K T}

theorem ChoiceMeas.mainSet (hC : ChoiceMeas C) : MeasurableSet {x | (C x).main = true} :=
  hC.main (measurableSet_singleton true)

theorem ChoiceMeas.massM (hC : ChoiceMeas C) (J : Dyad T) :
    Measurable fun x => mass ((C x).state.x J) := by
  unfold mass; exact Finset.measurable_sum _ (fun i _ => hC.x J i)

theorem ChoiceMeas.dotq (hC : ChoiceMeas C) (v : Vec K) :
    Measurable fun x => dot (C x).state.q v := by
  unfold dot; exact Finset.measurable_sum _ (fun i _ => (hC.q i).mul_const _)

theorem ChoiceMeas.dotp (hC : ChoiceMeas C) (v : Vec K) :
    Measurable fun x => dot (C x).p v := by
  unfold dot; exact Finset.measurable_sum _ (fun i _ => (hC.p i).mul_const _)

theorem ChoiceMeas.credit_sample (hC : ChoiceMeas C) (ell : LossTable K) (t : ℕ) :
    Measurable fun x => creditSample (C x) (ell t (C x).arm) := by
  have key := meas_dep (γ := ℝ) (h := fun (b : Fin K) (x : α) => if (C x).main then (0:ℝ) else
        ell t b * ((C x).state.q b / (C x).p b - 1)) hC.arm
    (fun b => Measurable.ite hC.mainSet measurable_const
      (measurable_const.mul (((hC.q b).div (hC.p b)).sub measurable_const)))
  exact key

theorem ChoiceMeas.denom (hC : ChoiceMeas C) :
    Measurable fun x => denominatorTerm (C x) := by
  have key := meas_dep (γ := ℝ) (h := fun (b : Fin K) (x : α) => if (C x).main then (0:ℝ) else
        alpha T * ∑ J ∈ (C x).state.active,
          (C x).state.rates J *
            ((C x).state.x J b / ((C x).p b * ((C x).p b + (C x).state.rates J)) +
              ((1 - mass ((C x).state.x J)) * (C x).state.q b + (C x).state.x J b) /
                (2 * ((C x).p b + (C x).state.rates J) ^ 2))) hC.arm
    (fun b => Measurable.ite hC.mainSet measurable_const
      (measurable_const.mul (sum_rand_meas _ _ hC.active (fun J =>
        (hC.rates J).mul (Measurable.add
          ((hC.x J b).div ((hC.p b).mul ((hC.p b).add (hC.rates J))))
          ((((measurable_const.sub (hC.massM J)).mul (hC.q b)).add (hC.x J b)).div
            (measurable_const.mul (((hC.p b).add (hC.rates J)).pow_const 2))))))))
  exact key

end

end SwitchingRegret.Dyadic.Meas2

namespace SwitchingRegret.Dyadic.Meas2

theorem negativeCredit_eq {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) :
    negativeCredit ell j tau xi = if h : (Finset.Icc tau T).Nonempty then
      max ((Finset.Icc tau T).sup' h (fun n => max 0 (-continuationCredit ell j tau xi n))) 0
      else 0 := by
  unfold negativeCredit
  split_ifs with h
  · apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_max_right _ _
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
        exact le_max_of_le_left (Finset.le_sup' (fun n => max 0 (-continuationCredit ell j tau xi n)) hn)
    · apply max_le
      · apply Finset.sup'_le
        intro n hn
        exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
          (fun n => max 0 (-continuationCredit ell j tau xi n)) hn))
      · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · have : Finset.Icc tau T = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
    simp [this]

theorem intervalRate_meas {K T : ℕ} (j : ℕ) (J : Dyad T) :
    Measurable fun xi : EpochSeed T => intervalRate K T j xi J := by
  unfold intervalRate rateSeed
  exact measurable_const.div (measurable_pi_apply _)

end SwitchingRegret.Dyadic.Meas2

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.Meas2

theorem solution {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) :
    Measurable (fun omega : RunSeed T => regretOn (run ell omega) ell u (Finset.Icc 1 T) false) ∧
      Measurable (fun omega : RunSeed T => decomposition (run ell omega) ell u) ∧
      Measurable (fun omega : RunSeed T => stabilityMinusCredit (run ell omega) ell) ∧
      Measurable (fun omega : RunSeed T => numEpochs (run ell omega)) ∧
      (∀ j, Measurable fun omega : RunSeed T => epochStart (run ell omega) j) ∧
      (∀ j, Measurable fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) ∧
      (∀ j, Measurable fun omega : RunSeed T => ((epochRounds (run ell omega) j).card : ℝ)) ∧
      (∀ j, Measurable fun omega : RunSeed T => epochCredit (run ell omega) ell j) := by
  have hR : ∀ t, ChoiceMeas (fun omega : RunSeed T => run ell omega t) :=
    fun t => run_choiceMeas ell t
  have hset : ∀ j t, MeasurableSet {omega : RunSeed T | (run ell omega t).state.epoch = j} :=
    fun j t => (hR t).epoch (measurableSet_singleton j)
  have hN : Measurable fun omega : RunSeed T => numEpochs (run ell omega) := (hR T).epoch
  have hregj : ∀ j, Measurable fun omega : RunSeed T =>
      regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true := by
    intro j
    simp only [regretOn, epochRounds, ↓reduceIte]
    exact sum_filter_meas _ (fun t omega => (run ell omega t).state.epoch = j) _
      (fun t _ => hset j t) (fun t _ => ((hR t).dotq (ell t)).sub measurable_const)
  have hcard : ∀ j, Measurable fun omega : RunSeed T => ((epochRounds (run ell omega) j).card : ℝ) := by
    intro j
    simp only [Finset.cast_card, epochRounds]
    exact sum_filter_meas _ (fun t omega => (run ell omega t).state.epoch = j) (fun _ _ => (1:ℝ))
      (fun t _ => hset j t) (fun t _ => measurable_const)
  have hcredj : ∀ j, Measurable fun omega : RunSeed T => epochCredit (run ell omega) ell j := by
    intro j
    simp only [epochCredit, epochRounds]
    exact sum_filter_meas _ (fun t omega => (run ell omega t).state.epoch = j) _
      (fun t _ => hset j t) (fun t _ => (hR t).credit_sample ell t)
  refine ⟨?_, ?_, ?_, hN, ?_, hregj, hcard, hcredj⟩
  · simp only [regretOn, Bool.false_eq_true, ↓reduceIte]
    exact Finset.measurable_sum _ (fun t _ => ((hR t).dotp (ell t)).sub measurable_const)
  · exact meas_dep (γ := ℝ) (a := fun omega : RunSeed T => numEpochs (run ell omega))
      (h := fun N omega => (∑ j ∈ Finset.Icc 1 N,
          regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) -
        ∑ j ∈ Finset.Icc 1 N, epochCredit (run ell omega) ell j) hN
      (fun N => (Finset.measurable_sum _ (fun j _ => hregj j)).sub
        (Finset.measurable_sum _ (fun j _ => hcredj j)))
  · exact meas_dep (γ := ℝ) (a := fun omega : RunSeed T => numEpochs (run ell omega))
      (h := fun N omega => (∑ j ∈ Finset.Icc 1 N,
          eta K T j * K * ((epochRounds (run ell omega) j).card : ℝ)) -
        ∑ j ∈ Finset.Icc 1 N, epochCredit (run ell omega) ell j) hN
      (fun N => (Finset.measurable_sum _ (fun j _ => measurable_const.mul (hcard j))).sub
        (Finset.measurable_sum _ (fun j _ => hcredj j)))
  · intro j
    have hf := filter_meas (α := RunSeed T) (dec := fun _ => inferInstance) (Finset.Icc 1 T)
      (fun t omega => (run ell omega t).state.epoch = j) (fun t _ => hset j t)
    exact (measurable_from_top
      (f := fun S : Finset ℕ => if h : S.Nonempty then S.min' h else T + 1)).comp hf
