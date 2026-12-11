-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_replay_law
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:41:56.725783+00:00
-- url     : https://prove2.me/submissions/e799a99f-70ac-4535-a0fa-7c8d093b76b9

import Theorems.hex_44.hex_62.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_step
import Theorems.hex_d2.hex_04.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_observables
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BigOperators
namespace AdaptiveRefresh.Main.RAMImplementation.ReplayLaw
local instance : BorelSpace (List ℝ) := ⟨rfl⟩
private abbrev adaptiveStep_measurable_uncurry (q : ℝ) := (ram_replay_step q).1
private abbrev gapStepConsumed_measurable (q : ℝ) := (ram_replay_step q).2.1
private abbrev adaptiveStep_map_eq (q : ℝ) := (ram_replay_step q).2.2
private theorem rawStepPair_map_eq :
    Measure.map (fun (ω : ℕ → ℝ) => (ω 0, fun i => ω (1 + i))) continuousTapeLaw =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod continuousTapeLaw :=
  adaptiveStep_map_eq (1/2) 0 (by norm_num) (by norm_num)
theorem tapeCons_measurable : Measurable tapeCons := by
  refine measurable_pi_lambda _ fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

theorem tapeCons_measurePreserving :
    MeasurePreserving tapeCons ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod continuousTapeLaw)
      continuousTapeLaw := by
  refine ⟨tapeCons_measurable, ?_⟩
  let split0 : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun ω => (ω 0, fun i => ω (1 + i))
  have hsplit : Measurable split0 :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun i => measurable_pi_apply (1 + i))
  have hcomp : tapeCons ∘ split0 = id := by
    ext ω k
    cases k with
    | zero => rfl
    | succ k => simp [Function.comp, split0, tapeCons, Nat.add_comm]
  rw [← rawStepPair_map_eq, Measure.map_map tapeCons_measurable hsplit, hcomp, Measure.map_id]

local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

local instance : IsProbabilityMeasure continuousTapeLaw := by
  unfold continuousTapeLaw
  infer_instance

theorem adaptiveTapeCoupling_measurable {State : Type*} [MeasurableSpace State]
    (q : ℝ) (mode : State → ℕ) (nextState : State → ℝ → State)
    (hmode : Measurable mode)
    (hnext : Measurable (fun p : State × ℝ => nextState p.1 p.2)) :
    ∀ N : ℕ, Measurable (fun p : State × (ℕ → ℝ) => adaptiveTapeCoupling q mode nextState N p.1 p.2)
  | 0 => measurable_snd
  | N + 1 => by
    have ih := adaptiveTapeCoupling_measurable q mode nextState hmode hnext N
    have hstep : Measurable (fun p : State × (ℕ → ℝ) => adaptiveStep q (mode p.1) p.2) :=
      (adaptiveStep_measurable_uncurry q).comp ((hmode.comp measurable_fst).prodMk measurable_snd)
    have hnext' : Measurable (fun p : State × (ℕ → ℝ) =>
        nextState p.1 (adaptiveStep q (mode p.1) p.2).1) :=
      hnext.comp (measurable_fst.prodMk (measurable_fst.comp hstep))
    have htail : Measurable (fun p : State × (ℕ → ℝ) =>
        adaptiveTapeCoupling q mode nextState N
          (nextState p.1 (adaptiveStep q (mode p.1) p.2).1)
          (adaptiveStep q (mode p.1) p.2).2) :=
      ih.comp (hnext'.prodMk (measurable_snd.comp hstep))
    exact tapeCons_measurable.comp ((measurable_fst.comp hstep).prodMk htail)

theorem adaptiveTapeCoupling_measurePreserving {State : Type*} [MeasurableSpace State]
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (mode : State → ℕ) (nextState : State → ℝ → State)
    (hmode : Measurable mode)
    (hnext : Measurable (fun p : State × ℝ => nextState p.1 p.2)) :
    ∀ (N : ℕ) (st : State),
      MeasurePreserving (adaptiveTapeCoupling q mode nextState N st)
        continuousTapeLaw continuousTapeLaw
  | 0, _ => MeasurePreserving.id continuousTapeLaw
  | N + 1, st => by
    have hm_all := adaptiveTapeCoupling_measurable q mode nextState hmode hnext (N + 1)
    have hm : Measurable (adaptiveTapeCoupling q mode nextState (N + 1) st) :=
      hm_all.comp (measurable_const.prodMk measurable_id)
    refine ⟨hm, ?_⟩
    let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
    let F : ℝ × (ℕ → ℝ) → ℝ × (ℕ → ℝ) :=
      fun p => (p.1, adaptiveTapeCoupling q mode nextState N (nextState st p.1) p.2)
    have hF_meas : Measurable F := by
      have ih_m := adaptiveTapeCoupling_measurable q mode nextState hmode hnext N
      have hst : Measurable (fun y : ℝ => nextState st y) :=
        hnext.comp (measurable_const.prodMk measurable_id)
      exact measurable_fst.prodMk (ih_m.comp ((hst.comp measurable_fst).prodMk measurable_snd))
    have hF_mp : MeasurePreserving F (μ₁.prod continuousTapeLaw) (μ₁.prod continuousTapeLaw) := by
      refine ⟨hF_meas, ?_⟩
      apply Measure.ext
      intro S hS
      rw [Measure.map_apply hF_meas hS, Measure.prod_apply (hF_meas hS), Measure.prod_apply hS]
      refine lintegral_congr fun y => ?_
      have ih := adaptiveTapeCoupling_measurePreserving q hq₀ hq₁ mode nextState hmode hnext N
        (nextState st y)
      have hslice : MeasurableSet {t : ℕ → ℝ | (y, t) ∈ S} :=
        hS.preimage (measurable_const.prodMk measurable_id)
      exact ih.measure_preimage hslice.nullMeasurableSet
    have hstep_mp : MeasurePreserving (adaptiveStep q (mode st)) continuousTapeLaw
        (μ₁.prod continuousTapeLaw) := by
      refine ⟨(adaptiveStep_measurable_uncurry q).comp (measurable_const.prodMk measurable_id), ?_⟩
      exact adaptiveStep_map_eq q (mode st) hq₀ hq₁
    have hcomp : adaptiveTapeCoupling q mode nextState (N + 1) st =
        tapeCons ∘ F ∘ adaptiveStep q (mode st) := rfl
    rw [hcomp]
    exact ((tapeCons_measurePreserving.comp hF_mp).comp hstep_mp).map_eq

private theorem pad_continuous (j : ℕ) : Continuous (fun xs => paddedRefTape xs j) := by
  induction j with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    intro xs
    cases xs with
    | nil => simp [ContinuousAt,nhds_nil,Filter.tendsto_pure_left]; exact fun _ hs => mem_of_mem_nhds hs
    | cons x xs => exact List.tendsto_cons_iff.mpr tendsto_fst
  | succ j ih =>
    apply continuous_iff_continuousAt.mpr
    intro xs
    cases xs with
    | nil => simp [ContinuousAt,nhds_nil,Filter.tendsto_pure_left]; exact fun _ hs => mem_of_mem_nhds hs
    | cons x xs => exact List.tendsto_cons_iff.mpr (ih.continuousAt.tendsto.comp tendsto_snd)


theorem paddedRefTape_measurable : Measurable paddedRefTape :=
  measurable_pi_iff.mpr fun j => (pad_continuous j).measurable

private theorem readCount_measurable (q : ℝ) :
    Measurable (fun x : ℕ × (ℕ → ℝ) => adaptiveReadCount q x.1 x.2) := by
  apply measurable_from_prod_countable_right
  intro k
  cases k with
  | zero => exact measurable_const
  | succ k => exact gapStepConsumed_measurable _ _

theorem referenceCursor_measurable {σ : Type*} [MeasurableSpace σ]
    (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ) (hm : Measurable mode)
    (hn : Measurable (fun x : σ × ℝ => next x.1 x.2)) (k : ℕ) :
    Measurable (fun x : σ × (ℕ → ℝ) => referenceCursor q mode next k x.1 x.2) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have input : Measurable (fun x : σ × (ℕ → ℝ) => (mode x.1,x.2)) := (hm.comp (measurable_fst (β := ℕ → ℝ))).prodMk measurable_snd
    have r : Measurable (fun x : σ × (ℕ → ℝ) => adaptiveStep q (mode x.1) x.2) := (adaptiveStep_measurable_uncurry q).comp input
    exact ((readCount_measurable q).comp input).add
      (ih.comp ((hn.comp (measurable_fst.prodMk (measurable_fst.comp r))).prodMk
        (measurable_snd.comp r)))

theorem decodedDrawCount_measurable {σ : Type*} [MeasurableSpace σ]
    (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ) (hm : Measurable mode)
    (hn : Measurable (fun x : σ × ℝ => next x.1 x.2)) (st : σ) :
    Measurable (decodedDrawCount q mode next st) := by
  have hl : Measurable (List.length : List ℝ → ℕ) :=
    (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable
  unfold decodedDrawCount
  apply (show Measurable (fun j : ℕ => j - 1) from measurable_of_countable _).comp
  apply measurable_find (fun (xs : List ℝ) => (show ∃ k, xs.length < referenceCursor q mode next k st (paddedRefTape xs) from ⟨xs.length+1, lt_of_lt_of_le (Nat.lt_succ_self _) ((referenceCursor_strict q mode next st _).id_le _)⟩))
  intro k
  exact measurableSet_lt hl ((referenceCursor_measurable q mode next hm hn k).comp
    (measurable_const.prodMk paddedRefTape_measurable))

theorem measurable_nat_select {α β} [MeasurableSpace α] [MeasurableSpace β]
    {key : α → ℕ} {f : ℕ → α → β} (hkey : Measurable key) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (key x) x) :=
  (measurable_from_prod_countable_left (f := fun p : α × ℕ => f p.2 p.1) hf).comp
    (measurable_id.prodMk hkey)

/-- Read the value at the earliest eligible clock tick, with a default when no
tick is eligible. Both the test and the value can depend on the tape history. -/
theorem measurable_first_clock {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : α → ℕ → Prop) [∀ x, DecidablePred (p x)] [∀ x, Decidable (∃ k, p x k)]
    (hp : ∀ k, MeasurableSet {x | p x k}) (v : ℕ → α → β)
    (hv : ∀ k, Measurable (v k)) (fallback : β) :
    Measurable (fun x => if h : ∃ k, p x k then v (Nat.find h) x else fallback) := by
  classical
  have he : MeasurableSet {x | ∃ k, p x k} := by
    simpa only [Set.setOf_exists] using MeasurableSet.iUnion hp
  let q := fun x k => p x k ∨ ¬ ∃ j, p x j
  have hq (x) : ∃ k, q x k := by
    by_cases h : ∃ k, p x k
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,Or.inl hk⟩
    · exact ⟨0,Or.inr h⟩
  have hm := measurable_find hq (fun k => (hp k).union he.compl)
  have h : Measurable (fun x => if ∃ k, p x k then v (Nat.find (hq x)) x else fallback) := Measurable.ite he (measurable_nat_select hm hv) (measurable_const (a := fallback))
  convert h using 1
  funext x
  by_cases hx : ∃ k, p x k
  · have heq : Nat.find (hq x) = Nat.find hx :=
      le_antisymm (Nat.find_min' _ (Or.inl (Nat.find_spec hx)))
        (Nat.find_min' _ ((Nat.find_spec (hq x)).resolve_right (fun hn => hn hx)))
    simpa [hx,heq]
  · simp [hx]

theorem continuous_realList_getD (j : ℕ) : Continuous (fun l : List ℝ => l.getD j 0) := by
  induction j with
  | zero =>
    apply continuous_iff_continuousAt.mpr
    intro l
    cases l with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons a l => exact List.tendsto_cons_iff.mpr tendsto_fst
  | succ j ih =>
    apply continuous_iff_continuousAt.mpr
    intro l
    cases l with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons a l => exact List.tendsto_cons_iff.mpr (ih.continuousAt.tendsto.comp tendsto_snd)

@[fun_prop] theorem measurable_realList_getD {α} [MeasurableSpace α] {l : α → List ℝ} {i : α → ℕ}
    (hl : Measurable l) (hi : Measurable i) : Measurable (fun x => (l x).getD (i x) 0) :=
  measurable_nat_select hi (fun j => (continuous_realList_getD j).measurable.comp hl)

/-- Enumerating a fixed-length tuple as a list is continuous in the tuple entries. -/
theorem continuous_realList_ofFn (n : ℕ) :
    Continuous (fun f : Fin n → ℝ => List.ofFn f) := by
  induction n with
  | zero => simpa [List.ofFn_zero] using (continuous_const : Continuous (fun _ : Fin 0 → ℝ => ([] : List ℝ)))
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact List.continuous_cons.comp
      ((continuous_apply (0 : Fin (n + 1))).prodMk
        (ih.comp (continuous_pi fun j => continuous_apply j.succ)))

theorem measurable_realList_of_length {α} [MeasurableSpace α] {l : α → List ℝ}
    (hlen : Measurable (fun x => (l x).length))
    (hentry : ∀ i, Measurable (fun x => (l x).getD i 0)) : Measurable l := by
  let run (n : ℕ) (x : α) := List.ofFn (fun i : Fin n => (l x).getD i 0)
  have hr (n : ℕ) : Measurable (run n) :=
    (continuous_realList_ofFn n).measurable.comp (measurable_pi_lambda _ (fun i => hentry i.val))
  have he (x : α) : run (l x).length x = l x := by
    apply List.ext_getElem (by simp [run])
    intro i h1 h2
    simp [run,List.getD_eq_getElem?_getD,h2]
  simpa only [he] using measurable_nat_select hlen hr

@[fun_prop] theorem measurable_realList_length : Measurable (List.length : List ℝ → ℕ) :=
  (continuous_iff_continuousAt.mpr List.continuousAt_length).measurable

@[fun_prop] theorem measurable_realList_append {α} [MeasurableSpace α] {l r : α → List ℝ}
    (hl : Measurable l) (hr : Measurable r) : Measurable (fun x => l x ++ r x) := by
  apply measurable_realList_of_length
  · simp only [List.length_append]; fun_prop
  · intro i
    have h : ∀ x, (l x ++ r x).getD i 0 = if i < (l x).length then (l x).getD i 0
        else (r x).getD (i-(l x).length) 0 := by
      intro x
      split
      · next h => simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
      · next h => simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_not_gt h)]
    simp only [h]
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_realList_length.comp hl)) <;> fun_prop
theorem sampledRAMMode_measurable (K n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (hS : Measurable S) : Measurable (sampledRAMMode K n m T η G S) := by
  classical
  let P := sampledRefreshProgram K
  let s := fun k (xs : List ℝ) => interaction P n m 0 T η G true S (fun i => xs.getD i 0) k
  have ho (k : ℕ) := ram_replay_observables P n m T k η G S hS (fun (xs : List ℝ) i => xs.getD i 0)
    (measurable_pi_lambda _ (fun _ => measurable_realList_getD measurable_id measurable_const))
  unfold sampledRAMMode
  refine measurable_first_clock (fun xs k => awaitsRAMDraw P (s k xs) xs.length) ?_
    (fun k xs => if (s k xs).machine.pc = 717 then (s k xs).machine.nr 40 else 0) ?_ 0
  · intro k
    obtain ⟨hd,hh,hpc,_,hlen,_⟩ := ho k
    have hb : MeasurableSet {i : ℕ | ∃ r, P[i]? = some (.uniform r)} := Set.to_countable _ |>.measurableSet
    exact (measurableSet_eq_fun hd measurable_const).inter
      ((measurableSet_eq_fun hh measurable_const).inter
        ((measurableSet_eq_fun hlen
          measurable_realList_length).inter (hpc hb)))
  · intro k
    obtain ⟨_,_,hpc,hreg,_,_⟩ := ho k
    exact Measurable.ite (measurableSet_eq_fun hpc measurable_const)
      hreg measurable_const

/-- The adaptive encoding for the concrete sampled program has exactly the RAM tape law. -/
theorem sampledTape_measurePreserving (K n m T N : ℕ) (η q : ℝ) (G : Graph)
    (S : Strategy) (hS : Measurable S) (hq : 0 < q) (hq' : q < 1) :
    MeasurePreserving (adaptiveTapeCoupling q (sampledRAMMode K n m T η G S)
      (fun xs y => xs ++ [y]) N []) continuousTapeLaw continuousTapeLaw := by
  apply adaptiveTapeCoupling_measurePreserving _ hq hq' _ _ (sampledRAMMode_measurable _ _ _ _ _ _ _ hS)
  exact measurable_realList_append measurable_fst
    (List.continuous_cons.measurable.comp (measurable_snd.prodMk (measurable_const (a := ([] : List ℝ)))))


private def appendDraw (xs : List ℝ) (y : ℝ) := xs ++ [y]

private lemma appendDraw_measurable : Measurable (fun z : List ℝ × ℝ => appendDraw z.1 z.2) := by
  letI : BorelSpace (List ℝ) := ⟨rfl⟩
  exact measurable_realList_append measurable_fst
    (List.continuous_cons.measurable.comp (measurable_snd.prodMk (measurable_const (a := ([] : List ℝ)))))

theorem sampledReplayStrategy_measurable (K n m T N : ℕ) (η q : ℝ) (G : Graph)
    (S : Strategy) (hS : Measurable S) : Measurable (sampledReplayStrategy K n m T N η q G S) := by
  classical
  let mode := sampledRAMMode K n m T η G S
  let P := sampledRefreshProgram K
  let d := fun hist : History => decodedDrawCount q mode appendDraw [] hist.2.2
  let ram := fun hist : History => adaptiveTapeCoupling q mode appendDraw N [] (paddedRefTape hist.2.2)
  let s := fun k hist => interaction P n m 0 T η G true S (ram hist) k
  have hmode := sampledRAMMode_measurable K n m T η G S hS
  have hx : Measurable (fun h : History => h.2.2) := measurable_snd.comp measurable_snd
  have hd : Measurable d := (decodedDrawCount_measurable q mode appendDraw hmode appendDraw_measurable []).comp hx
  have hr : Measurable ram := (adaptiveTapeCoupling_measurable q mode appendDraw hmode appendDraw_measurable N).comp
    (measurable_const.prodMk (paddedRefTape_measurable.comp hx))
  have ho (k : ℕ) := ram_replay_observables P n m T k η G S hS ram hr
  refine measurable_first_clock (fun hist k => awaitsRAMQuery P (s k hist) (d hist)) ?_
    (fun k hist => S (queryPacket (s k hist))) (fun k => hS.comp (ho k).2.2.2.2.2) ([],[])
  intro k
  obtain ⟨hdone,hhalt,hcounter,_,hlen,_⟩ := ho k
  have hpc : MeasurableSet {i : ℕ | P[i]? = some .yield} := (Set.to_countable _).measurableSet
  exact (measurableSet_eq_fun hdone measurable_const).inter
    ((measurableSet_eq_fun hhalt measurable_const).inter
      ((measurableSet_eq_fun hlen hd).inter
        (hcounter hpc)))


end AdaptiveRefresh.Main.RAMImplementation.ReplayLaw

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
theorem solution (K n m T : ℕ) (η q : ℝ) (G : Graph) (S : Strategy)
    (hS : Measurable S) (hq : 0 < q) (hu : q < 1) :
    Measurable (replayAdversary K n m T η q G S) ∧
    MeasurePreserving (replayTape K n m T η q G S) continuousTapeLaw continuousTapeLaw :=
  ⟨ReplayLaw.sampledReplayStrategy_measurable _ _ _ _ _ _ _ _ _ hS,
    ReplayLaw.sampledTape_measurePreserving _ _ _ _ _ _ _ _ _ hS hq hu⟩
