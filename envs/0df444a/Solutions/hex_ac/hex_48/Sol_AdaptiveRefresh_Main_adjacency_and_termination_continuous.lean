-- Prove2me | solution 1 for AdaptiveRefresh.Main.adjacency_and_termination_continuous
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-09T23:17:16.751409+00:00
-- url     : https://prove2.me/submissions/1a0a4c47-9a36-4520-8dcd-48b374d9bba0

import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
import Definitions.hex_9f.hex_40.Def_AdaptiveRefresh_Main_MatrixProcess
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Filtration
import Theorems.hex_49.hex_aa.Thm_AdaptiveRefresh_Main_contractive_freedman
import Theorems.hex_d3.hex_e1.Thm_AdaptiveRefresh_Main_estimated_counter
import Theorems.hex_a0.hex_3d.Thm_AdaptiveRefresh_Main_refresh_count_continuous
import Theorems.hex_0f.hex_3c.Thm_AdaptiveRefresh_Main_true_counter_continuous
import Theorems.hex_97.hex_41.Thm_AdaptiveRefresh_Main_variance_counter

open MeasureTheory ProbabilityTheory

namespace AdaptiveRefresh.Main

local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

def tapeCoordinateSpace (i : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun ω => ω i) inferInstance

theorem tapeCoordinateSpace_le (i : ℕ) : tapeCoordinateSpace i ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  (measurable_pi_apply i).comap_le

/-- Information in analytical state i consists of coordinates 0 through i-1. -/
def tapePast : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq i := ⨆ j ∈ Set.Iio i, tapeCoordinateSpace j
  mono' i j hij := iSup_le fun k => iSup_le fun hk =>
    le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hij) le_rfl)
  le' i := iSup_le fun k => iSup_le fun _ => tapeCoordinateSpace_le k

theorem tapePast_measurable_coordinate {i j : ℕ} (h : j < i) :
    Measurable[tapePast i] (fun ω : ℕ → ℝ => ω j) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le j (le_iSup_of_le (show j ∈ Set.Iio i from h) le_rfl)

theorem continuousTapeLaw_fresh_indep (i : ℕ) :
    Indep (tapeCoordinateSpace i) (tapePast i) continuousTapeLaw := by
  have ht : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) => ω k) continuousTapeLaw := by
    unfold continuousTapeLaw
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  have hs : Disjoint ({i} : Set ℕ) (Set.Iio i) := by simp
  have hind : Indep (⨆ j ∈ ({i} : Set ℕ), tapeCoordinateSpace j)
      (⨆ j ∈ Set.Iio i, tapeCoordinateSpace j) continuousTapeLaw :=
    indep_iSup_of_disjoint (m := tapeCoordinateSpace) tapeCoordinateSpace_le ht.iIndep hs
  rw [iSup_singleton] at hind
  exact hind

/-- Conditional expectation of a fixed function of the next draw is its ordinary
uniform expectation. -/
theorem continuousTapeLaw_condExp_fresh (i : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    continuousTapeLaw[fun ω => f (ω i) | tapePast i] =ᵐ[continuousTapeLaw]
      fun _ => ∫ x, f x ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
  have hmap : continuousTapeLaw.map (fun ω : ℕ → ℝ => ω i) =
      (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    unfold continuousTapeLaw
    exact Measure.infinitePi_map_eval _ i
  have h : Measurable[tapeCoordinateSpace i] (fun ω : ℕ → ℝ => f (ω i)) :=
    hf.comp (Measurable.of_comap_le le_rfl)
  have hc := condExp_indep_eq (tapeCoordinateSpace_le i) (tapePast.le i)
    h.stronglyMeasurable (continuousTapeLaw_fresh_indep i)
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  exact hc

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

local instance : BorelSpace (List ℝ) := ⟨rfl⟩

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

/-- A list of already read tape entries is measurable with respect to the past. -/
theorem tapePast_measurable_history (i : ℕ) (indices : List ℕ)
    (h : ∀ j ∈ indices, j < i) :
    Measurable[tapePast i] (fun ω : ℕ → ℝ => indices.map ω) := by
  have hMeas : Measurable[tapePast i]
      (fun (ω : ℕ → ℝ) (j : Fin indices.length) => ω (indices[j])) := by
    letI : MeasurableSpace (ℕ → ℝ) := tapePast i
    exact measurable_pi_iff.mpr fun j => tapePast_measurable_coordinate (h _ (List.getElem_mem j.isLt))
  have he : (fun (ω : ℕ → ℝ) => indices.map ω) =
      (fun ω => List.ofFn (fun j : Fin indices.length => ω (indices[j]))) := by
    funext ω
    exact (List.ofFn_getElem_eq_map indices ω).symm
  rw [he]
  exact (continuous_realList_ofFn indices.length).measurable.comp hMeas

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

local instance : BorelSpace (List ℝ) := ⟨rfl⟩
local instance : BorelSpace (List ℕ) := ⟨rfl⟩

/-- For a fixed branch of execution, the only nonconstant part of the state is
the list of tape values exposed in the history. -/
structure CounterShell (n : ℕ) where
  state : RefreshState n
  read : List ℕ

def CounterShell.render {n : ℕ} (c : CounterShell n) (ω : ℕ → ℝ) : RefreshState n :=
  {c.state with history := (c.state.history.1, c.state.history.2.1, c.read.map ω)}

def CounterShell.strategyInput {n : ℕ} (c : CounterShell n) (ω : ℕ → ℝ) : History :=
  let s := c.render ω
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)

theorem CounterShell.strategyInput_measurable {n : ℕ} (c : CounterShell n) (i : ℕ)
    (hRead : ∀ j ∈ c.read, j < i) :
    Measurable[tapePast i] c.strategyInput := by
  change Measurable[tapePast i] (fun ω : ℕ → ℝ =>
    (c.state.history.1 ++ [c.state.H.length] ++ c.state.H.flatMap (fun e => [e.id, e.u, e.v]),
      c.state.history.2.1 ++ c.state.H.map Edge.weight, c.read.map ω))
  exact measurable_const.prodMk
    (measurable_const.prodMk (tapePast_measurable_history i c.read hRead))

instance : MeasurableSpace (Option ℕ) := ⊤

instance : DiscreteMeasurableSpace (Option ℕ) := by
  change @DiscreteMeasurableSpace (Option ℕ) ⊤
  infer_instance

def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none

def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none

theorem decodeDeleteResponse_measurable : Measurable decodeDeleteResponse := by
  have hlen : Continuous (List.length : List ℝ → ℕ) :=
    continuous_iff_continuousAt.mpr List.continuousAt_length
  unfold decodeDeleteResponse
  refine Measurable.ite ?_ ((measurable_of_countable decodeDeleteCommand).comp measurable_fst)
    measurable_const
  exact (hlen.measurable.comp measurable_snd) (measurableSet_singleton 0)

theorem CounterShell.strategyDeletion_measurable {n : ℕ} (c : CounterShell n) (i : ℕ)
    (hRead : ∀ j ∈ c.read, j < i) (S : Strategy) (hS : Measurable S) :
    Measurable[tapePast i] (fun ω => decodeDeleteResponse (S (c.strategyInput ω))) :=
  decodeDeleteResponse_measurable.comp (hS.comp (c.strategyInput_measurable i hRead))

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

/-- Deterministic work chosen before reading the next tape entry. -/
inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)

noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
    (s : RefreshState n) (command : Option ℕ) : CounterControl n :=
  if s.stopped then .idle else
    match s.pending with
    | e :: es => .sample e es
    | [] =>
      match counterChoice Δ false s with
      | some u => .refresh u true none
      | none =>
        match degreeChoice η Δ s with
        | some u => .refresh u false none
        | none =>
          if t ≤ s.deletions then .stop else
            match command with
            | none => .stop
            | some id =>
              match s.live.find? (fun e => e.id = id) with
              | none => .stop
              | some e => if hu : e.u < n then .refresh ⟨e.u, hu⟩ false (some id) else .stop

def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)

def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}

noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
    CounterControl n → RefreshState n
  | .idle => s
  | .stop => {s with stopped := true}
  | .sample e es =>
    let H := if x < p then s.H ++ [{e with weight := p⁻¹}] else s.H
    {s with
      transient := s.transient ++ [e], H := H, pending := es,
      variance := fun v => s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0,
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}
  | .refresh u isCounter none => contract u isCounter false x s
  | .refresh u isCounter (some id) => contract u isCounter false x (counterWithDeletion s id)

theorem refreshStep_applyCounterControl (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    refreshStep n G η t false S ω i s =
      applyCounterControl (samplingRate η (initialMaxDegree n G) G.length) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [refreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [refreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
        counterStrategyInput]
      cases hctr : counterChoice (initialMaxDegree n G) false s with
      | some u => simp [applyCounterControl, hpend]
      | none =>
        cases hdeg : degreeChoice η (initialMaxDegree n G) s with
        | some u => simp [applyCounterControl, hpend]
        | none =>
          by_cases ht : t ≤ s.deletions
          · simp [ht, applyCounterControl, hpend]
          · simp only [ht, ↓reduceIte]
            generalize S
              (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) = response
            rcases response with ⟨cmd, values⟩
            rcases values with _ | ⟨_, _⟩
            · rcases cmd with _ | ⟨tag, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨id, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨_, _⟩
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              simp only [Nat.zero_add, decodeDeleteResponse, List.length_nil, ↓reduceIte, decodeDeleteCommand]
              cases hfind : s.live.find? (fun e => e.id = id) with
              | none => simp [applyCounterControl, hpend]
              | some e =>
                by_cases hu : e.u < n <;>
                  simp [hu, applyCounterControl, counterWithDeletion, counterStrategyInput, hpend, hst]
            · cases cmd <;> simp [decodeDeleteResponse, applyCounterControl, hpend]
  · simp [refreshStep, counterControl, applyCounterControl, hst]

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

/-- The index used by the incident-edge draw. On the half-open unit interval the
upper clamp is inactive. -/
theorem incidentDraw_index_bucket (d k : ℕ) (hk : k < d) (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    min (Nat.floor (x * (d : ℝ))) (d - 1) = k ↔
      x ∈ Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx0 : 0 ≤ x * (d : ℝ) := mul_nonneg hx.1 hd.le
  have hxd : x * (d : ℝ) < d := by
    simpa using mul_lt_mul_of_pos_right hx.2 hd
  have hf : Nat.floor (x * (d : ℝ)) < d := (Nat.floor_lt hx0).mpr hxd
  rw [min_eq_left (show Nat.floor (x * (d : ℝ)) ≤ d - 1 by omega), Nat.floor_eq_iff hx0]
  simp only [Set.mem_Ico, div_le_iff₀ hd, lt_div_iff₀ hd]

/-- The indexed edge is returned on its bucket in the unit interval. -/
theorem incidentDraw_eq_getElem_of_bucket (E : Graph) (k : Fin E.length) (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (h : x ∈ Set.Ico ((k.val : ℝ) / E.length) (((k.val : ℝ) + 1) / E.length)) :
    incidentDraw E x = some E[k] := by
  have hi := (incidentDraw_index_bucket E.length k.val k.isLt x hx).mpr h
  unfold incidentDraw
  rw [hi, List.getElem?_eq_getElem k.isLt]
  rfl

/-- Each valid incident-edge index has exactly mass 1/d under continuous sampling. -/
theorem incidentDraw_bucket_measure (d k : ℕ) (hk : k < d) :
    (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
      {x | min (Nat.floor (x * (d : ℝ))) (d - 1) = k} = ENNReal.ofReal ((d : ℝ)⁻¹) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Measure.restrict_apply' measurableSet_Ico]
  have hsubset : Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d) ⊆ Set.Ico 0 1 := by
    intro x hx
    refine ⟨(by positivity : 0 ≤ (k : ℝ) / d).trans hx.1, hx.2.trans_le ?_⟩
    rw [div_le_one hd]
    exact_mod_cast (show k + 1 ≤ d by omega)
  have heq : {x : ℝ | min (Nat.floor (x * (d : ℝ))) (d - 1) = k} ∩
      Set.Ico (0 : ℝ) 1 = Set.Ico ((k : ℝ) / d) (((k : ℝ) + 1) / d) := by
    ext x
    constructor
    · rintro ⟨ha, hx⟩
      exact (incidentDraw_index_bucket d k hk x hx).mp ha
    · intro hx
      exact ⟨(incidentDraw_index_bucket d k hk x (hsubset hx)).mpr hx, hsubset hx⟩
  rw [heq, Real.volume_Ico]
  congr 1
  ring

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

def CounterShell.withDeletion {n : ℕ} (c : CounterShell n) (id : ℕ) : CounterShell n :=
  ⟨counterWithDeletion c.state id, c.read⟩

theorem CounterShell.render_withDeletion {n : ℕ} (c : CounterShell n) (id : ℕ) (ω : ℕ → ℝ) :
    (c.withDeletion id).render ω = counterWithDeletion (c.render ω) id := rfl

/-- Replace a draw by the left endpoint of its incident-index bucket. -/
noncomputable def incidentRepresentative (d : ℕ) (floor : ℕ) : ℝ :=
  ((min floor (d - 1) : ℕ) : ℝ) / (d : ℝ)

theorem incidentDraw_representative (E : Graph) (x : ℝ) :
    incidentDraw E (incidentRepresentative E.length (Nat.floor (x * (E.length : ℝ)))) =
      incidentDraw E x := by
  cases E with
  | nil => simp [incidentDraw]
  | cons e es =>
    let E : Graph := e :: es
    let d := E.length
    have hd : 0 < d := by simp [d, E]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    let j := min (Nat.floor (x * (d : ℝ))) (d - 1)
    have hj : j < d := by
      have h := min_le_right (Nat.floor (x * (d : ℝ))) (d - 1)
      change j ≤ d - 1 at h
      omega
    let k : Fin d := ⟨j, hj⟩
    have hk : ((j : ℝ) / d) ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hd']
      exact_mod_cast hj
    have hbucket : ((j : ℝ) / d) ∈ Set.Ico ((k.val : ℝ) / d) (((k.val : ℝ) + 1) / d) :=
      ⟨le_rfl, (div_lt_div_iff_of_pos_right hd').mpr (lt_add_one _)⟩
    change incidentDraw E ((j : ℝ) / d) = incidentDraw E x
    rw [incidentDraw_eq_getElem_of_bucket E k _ hk hbucket]
    unfold incidentDraw
    rw [List.getElem?_eq_getElem hj]
    rfl

theorem CounterShell.render_contract {n : ℕ} (c : CounterShell n)
    (u : Fin n) (isCounter : Bool) (rep : ℝ) (i : ℕ) (ω : ℕ → ℝ)
    (h : incidentDraw (incident c.state.live u.val) rep =
      incidentDraw (incident c.state.live u.val) (ω i)) :
    (CounterShell.mk (contract u isCounter false rep c.state) (c.read ++ [i])).render ω =
      contract u isCounter false (ω i) (c.render ω) := by
  simp [render, contract, h]

noncomputable def CounterShell.drawClass {n : ℕ} (c : CounterShell n)
    (p : ℝ) (ctl : CounterControl n) (x : ℝ) : Bool × ℕ :=
  match ctl with
  | .sample _ _ => (decide (x < p), 0)
  | .refresh u _ del =>
    let s := match del with | none => c.state | some id => (c.withDeletion id).state
    (false, Nat.floor (x * ((incident s.live u.val).length : ℝ)))
  | _ => (false, 0)

theorem CounterShell.drawClass_measurable {n : ℕ} (c : CounterShell n)
    (p : ℝ) (ctl : CounterControl n) : Measurable (c.drawClass p ctl) := by
  cases ctl with
  | idle => exact measurable_const
  | stop => exact measurable_const
  | sample e es =>
    have h : Measurable (fun x : ℝ => decide (x < p)) := by
      have he : (fun x : ℝ => decide (x < p)) = fun x => if x < p then true else false := by
        funext x
        by_cases hx : x < p <;> simp [hx]
      rw [he]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    exact h.prodMk measurable_const
  | refresh u flag del =>
    exact measurable_const.prodMk
      ((measurable_id.mul_const _).nat_floor)

noncomputable def CounterShell.applyClass {n : ℕ} (c : CounterShell n)
    (p : ℝ) (ctl : CounterControl n) (key : Bool × ℕ) (i : ℕ) : CounterShell n :=
  match ctl with
  | .idle => c
  | .stop => {c with state := {c.state with stopped := true}}
  | .sample e es =>
    ⟨applyCounterControl p (if key.1 then p - 1 else p) c.state (.sample e es), c.read ++ [i]⟩
  | .refresh u flag del =>
    let c' := match del with | none => c | some id => c.withDeletion id
    let rep := incidentRepresentative (incident c'.state.live u.val).length key.2
    ⟨contract u flag false rep c'.state, c'.read ++ [i]⟩

theorem CounterShell.render_applyClass {n : ℕ} (c : CounterShell n) (p : ℝ)
    (ctl : CounterControl n) (i : ℕ) (ω : ℕ → ℝ) :
    (c.applyClass p ctl (c.drawClass p ctl (ω i)) i).render ω =
      applyCounterControl p (ω i) (c.render ω) ctl := by
  cases ctl with
  | idle => rfl
  | stop => rfl
  | sample e es =>
    by_cases h : ω i < p <;> simp [applyClass, drawClass, applyCounterControl, render, h, sub_lt_self]
  | refresh u flag del =>
    cases del with
    | none =>
      exact c.render_contract u flag _ i ω (incidentDraw_representative _ _)
    | some id =>
      rw [applyCounterControl, ← render_withDeletion]
      exact (c.withDeletion id).render_contract u flag _ i ω (incidentDraw_representative _ _)

theorem CounterShell.read_applyClass {n : ℕ} (c : CounterShell n) (p : ℝ)
    (ctl : CounterControl n) (key : Bool × ℕ) (i : ℕ) (h : ∀ j ∈ c.read, j < i) :
    ∀ j ∈ (c.applyClass p ctl key i).read, j < i + 1 := by
  cases ctl with
  | idle => exact fun j hj => Nat.lt_succ_of_lt (h j hj)
  | stop => exact fun j hj => Nat.lt_succ_of_lt (h j hj)
  | sample =>
    intro j hj
    simp only [applyClass, List.mem_append, List.mem_singleton] at hj
    rcases hj with hmem | rfl
    · exact Nat.lt_succ_of_lt (h j hmem)
    · exact Nat.lt_succ_self _
  | refresh u flag del =>
    cases del <;> intro j hj <;>
      simp only [applyClass, withDeletion, List.mem_append, List.mem_singleton] at hj <;>
      rcases hj with hmem | rfl
    all_goals first | exact Nat.lt_succ_of_lt (h j hmem) | exact Nat.lt_succ_self _

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

/-- A countable measurable cover on which an execution state has a fixed shell. -/
def CounterShellCover {n : ℕ} (i : ℕ) (run : (ℕ → ℝ) → RefreshState n) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (cell : ι → Set (ℕ → ℝ)) (shell : ι → CounterShell n),
    (∀ j, MeasurableSet[tapePast i] (cell j)) ∧
    (∀ j k, k ∈ (shell j).read → k < i) ∧
    (∀ j ω, ω ∈ cell j → run ω = (shell j).render ω) ∧
    ∀ ω, ∃ j, ω ∈ cell j

theorem counterControl_render {n : ℕ} (Δ η : ℝ) (t : ℕ) (c : CounterShell n) (ω : ℕ → ℝ)
    (cmd : Option ℕ) : counterControl Δ η t (c.render ω) cmd = counterControl Δ η t c.state cmd := rfl

theorem counterStrategyInput_render {n : ℕ} (c : CounterShell n) (ω : ℕ → ℝ) :
    counterStrategyInput (c.render ω) = c.strategyInput ω := rfl

theorem counterShellCover_refreshRun (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (i : ℕ) :
    CounterShellCover i (fun ω => refreshRun n G η t false S ω i) := by
  classical
  induction i with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => ⟨{live := G, pending := G}, []⟩,
      fun _ => MeasurableSet.univ, ?_, ?_, fun _ => ⟨(), Set.mem_univ _⟩⟩
    · simp
    · intro j ω hω
      rfl
  | succ i ih =>
    obtain ⟨ι, hCount, cell, shell, hMeas, hRead, hRender, hCover⟩ := ih
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ G.length
    let cmd (j : ι) (ω : ℕ → ℝ) : Option ℕ := decodeDeleteResponse (S ((shell j).strategyInput ω))
    let ctl (j : ι) (k : Option ℕ) : CounterControl n := counterControl Δ η t (shell j).state k
    let key (j : ι) (k : Option ℕ) (ω : ℕ → ℝ) : Bool × ℕ :=
      (shell j).drawClass p (ctl j k) (ω i)
    let ι' := ι × Option ℕ × (Bool × ℕ)
    let cell' (a : ι') : Set (ℕ → ℝ) :=
      cell a.1 ∩ (cmd a.1 ⁻¹' {a.2.1}) ∩ (key a.1 a.2.1 ⁻¹' {a.2.2})
    let shell' (a : ι') := (shell a.1).applyClass p (ctl a.1 a.2.1) a.2.2 i
    letI : Countable ι := hCount
    have hle : tapePast i ≤ tapePast (i + 1) := tapePast.mono (Nat.le_succ i)
    have hcmd (j : ι) : Measurable[tapePast i] (cmd j) :=
      (shell j).strategyDeletion_measurable i (hRead j) S hS
    have hkey (j : ι) (k : Option ℕ) : Measurable[tapePast (i + 1)] (key j k) :=
      ((shell j).drawClass_measurable p (ctl j k)).comp
        (tapePast_measurable_coordinate (Nat.lt_succ_self i))
    refine ⟨ι', inferInstance, cell', shell', ?_, ?_, ?_, ?_⟩
    · intro a
      exact ((hle _ (hMeas a.1)).inter (hle _ (hcmd a.1 (measurableSet_singleton a.2.1)))).inter
        (hkey a.1 a.2.1 (measurableSet_singleton a.2.2))
    · intro a
      exact (shell a.1).read_applyClass p (ctl a.1 a.2.1) a.2.2 i (hRead a.1)
    · rintro ⟨j, k, b⟩ ω ⟨⟨hj, hk⟩, hb⟩
      change cmd j ω = k at hk
      change key j k ω = b at hb
      have hOld : refreshRun n G η t false S ω i = (shell j).render ω := hRender j ω hj
      change refreshStep n G η t false S ω i (refreshRun n G η t false S ω i) = _
      rw [hOld, refreshStep_applyCounterControl,
        counterStrategyInput_render, counterControl_render]
      change applyCounterControl p (ω i) ((shell j).render ω) (ctl j (cmd j ω)) =
        ((shell j).applyClass p (ctl j k) b i).render ω
      rw [hk, ← hb]
      exact ((shell j).render_applyClass p (ctl j k) i ω).symm
    · intro ω
      obtain ⟨j, hj⟩ := hCover ω
      exact ⟨(j, cmd j ω, key j (cmd j ω) ω), ⟨⟨hj, rfl⟩, rfl⟩⟩

/-- A history-independent observation of the selected control and current state
is measurable before the next tape draw. -/
theorem counterControl_observation_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) (hS : Measurable S) (i : ℕ)
    (observe : RefreshState n → CounterControl n → α)
    (hObserve : ∀ c ω a, observe (CounterShell.render c ω) a = observe c.state a) :
    Measurable[tapePast i] (fun ω =>
      let s := refreshRun n G η t false S ω i
      observe s (counterControl (initialMaxDegree n G) η t s
        (decodeDeleteResponse (S (counterStrategyInput s))))) := by
  classical
  obtain ⟨ι, hCount, cell, shell, hMeas, hRead, hRender, hCover⟩ := counterShellCover_refreshRun n G η t S hS i
  letI : Countable ι := hCount
  let cmd (j : ι) (ω : ℕ → ℝ) := decodeDeleteResponse (S ((shell j).strategyInput ω))
  let ctl (j : ι) (k : Option ℕ) := counterControl (initialMaxDegree n G) η t (shell j).state k
  intro s _
  have heq : {ω : ℕ → ℝ | (let a := refreshRun n G η t false S ω i
      observe a (counterControl (initialMaxDegree n G) η t a
        (decodeDeleteResponse (S (counterStrategyInput a))))) ∈ s} =
      ⋃ (j : ι), ⋃ (k : Option ℕ), ⋃ (_ : observe (shell j).state (ctl j k) ∈ s),
        cell j ∩ (cmd j ⁻¹' {k}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hCover ω
      refine ⟨j, cmd j ω, ?_, hj, rfl⟩
      simpa only [hRender j ω hj, counterStrategyInput_render, counterControl_render, hObserve, ctl, cmd] using h
    · rintro ⟨j, k, hs, hj, hk⟩
      have hOld : refreshRun n G η t false S ω i = (shell j).render ω := hRender j ω hj
      rw [hOld, counterStrategyInput_render, counterControl_render, hObserve]
      change observe (shell j).state (ctl j (cmd j ω)) ∈ s
      rwa [hk]
  change MeasurableSet[tapePast i] {ω : ℕ → ℝ | (let a := refreshRun n G η t false S ω i
      observe a (counterControl (initialMaxDegree n G) η t a
        (decodeDeleteResponse (S (counterStrategyInput a))))) ∈ s}
  rw [heq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (hMeas j).inter ((shell j).strategyDeletion_measurable i (hRead j) S hS (measurableSet_singleton k))

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

/-- The contribution to the estimated counter at v from a single incident draw. -/
noncomputable def counterDrawContribution {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) : ℝ :=
  let edges := incident s.live u.val
  match incidentDraw edges x with
  | none => 0
  | some e => if v.val = (if e.u = u.val then e.v else e.u) then (edges.length : ℝ) else 0

/-- The diagonal increment after resetting the contracted vertex's coordinate. -/
noncomputable def counterDrawIncrement {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) : ℝ :=
  (if v = u then 0 else (multiplicity s.live u.val v.val : ℝ)) -
    counterDrawContribution s u v x

theorem contract_counter_error_entry {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (isCounter : Bool) (x : ℝ) :
    (contract u isCounter false x s).trueCounter v -
        (contract u isCounter false x s).estimated v =
      (if v = u then 0 else s.trueCounter v - s.estimated v) +
        counterDrawIncrement s u v x := by
  classical
  cases hd : incidentDraw (incident s.live u.val) x with
  | none =>
    by_cases hv : v = u <;>
      simp [contract, counterDrawIncrement, counterDrawContribution, hd, hv,
        Function.update_apply] <;> ring
  | some e =>
    by_cases hv : v = u <;>
      simp [contract, counterDrawIncrement, counterDrawContribution, hd, hv,
        Function.update_apply] <;> ring

/-- Centering the increment at the incidence multiplicity cancels its mean. -/
theorem counterDraw_twoPoint_mean (d k : ℝ) (hd : 0 < d) :
    (k / d) * (k - d) + (1 - k / d) * k = 0 := by
  field_simp [hd.ne']
  <;> ring

/-- Exact second moment of a centered counter increment with multiplicity k at degree d. -/
theorem counterDraw_twoPoint_secondMoment (d k : ℝ) (hd : 0 < d) :
    (k / d) * (k - d) ^ 2 + (1 - k / d) * k ^ 2 = k * (d - k) := by
  field_simp [hd.ne']
  <;> ring

theorem counterDraw_secondMoment_le (d k Δ : ℝ)
    (hd : 0 < d) (hk : 0 ≤ k) (hΔ : d ≤ Δ) :
    (k / d) * (k - d) ^ 2 + (1 - k / d) * k ^ 2 ≤ Δ * k := by
  rw [counterDraw_twoPoint_secondMoment d k hd, mul_comm Δ]
  exact mul_le_mul_of_nonneg_left (by linarith) hk

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

theorem multiplicity_le_incident_length (G : Graph) (u v : ℕ) :
    multiplicity G u v ≤ (incident G u).length := by
  let related (e : Edge) : Bool :=
    decide ((e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v))
  have h : G.filter related = (incident G u).filter related := by
    unfold incident
    rw [List.filter_filter]
    congr 1
    funext e
    by_cases hall : (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v)
    · have hInc : e.u = u ∨ e.v = u := hall.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      simp only [related, hall, hInc, decide_true, Bool.and_self]
    · simp only [related, hall, decide_false]
      cases (decide (e.u = u ∨ e.v = u)) <;> rfl
  have he : multiplicity G u v = (G.filter related).length := by
    unfold multiplicity
    congr 1
    apply List.filter_congr
    intro e _
    simp [related, and_comm]
  rw [he, h]
  exact List.length_filter_le _ _

theorem counterDrawContribution_bounds {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) :
    0 ≤ counterDrawContribution s u v x ∧
      counterDrawContribution s u v x ≤ ((incident s.live u.val).length : ℝ) := by
  classical
  cases hd : incidentDraw (incident s.live u.val) x with
  | none => simp [counterDrawContribution, hd]
  | some e =>
    by_cases h : v.val = (if e.u = u.val then e.v else e.u) <;>
      simp [counterDrawContribution, hd, h]

theorem counterDrawIncrement_abs_le {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (x : ℝ) (Δ : ℝ)
    (hdeg : ((incident s.live u.val).length : ℝ) ≤ Δ) :
    |counterDrawIncrement s u v x| ≤ Δ := by
  obtain ⟨hlo, hhi⟩ := counterDrawContribution_bounds s u v x
  have hmult : (multiplicity s.live u.val v.val : ℝ) ≤
      ((incident s.live u.val).length : ℝ) := by exact_mod_cast multiplicity_le_incident_length s.live u.val v.val
  have hzero : 0 ≤ (multiplicity s.live u.val v.val : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ ((incident s.live u.val).length : ℝ) := Nat.cast_nonneg _
  unfold counterDrawIncrement
  split <;> apply abs_le.mpr <;> constructor <;> linarith

theorem contract_trueCounter_le_previous_add_degree {n : ℕ}
    (s : RefreshState n) (u v : Fin n) (isCounter exact : Bool) (x : ℝ) (Δ : ℝ)
    (hOld : 0 ≤ s.trueCounter v) (hdeg : ((incident s.live u.val).length : ℝ) ≤ Δ) :
    (contract u isCounter exact x s).trueCounter v ≤ s.trueCounter v + Δ := by
  have hΔ : 0 ≤ Δ := (Nat.cast_nonneg _).trans hdeg
  have hmult : (multiplicity s.live u.val v.val : ℝ) ≤ Δ :=
    (by exact_mod_cast multiplicity_le_incident_length s.live u.val v.val :
      (multiplicity s.live u.val v.val : ℝ) ≤ (incident s.live u.val).length).trans hdeg
  by_cases huv : v = u
  · subst v
    simpa [contract] using add_nonneg hOld hΔ
  · simp [contract, huv]
    linarith

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

noncomputable def resetProjection {n : ℕ} (u : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => if v = u then 0 else 1)

theorem resetProjection_transpose {n : ℕ} (u : Fin n) :
    (resetProjection u).transpose = resetProjection u := by
  simp [resetProjection]

theorem resetProjection_diagonal {n : ℕ} (u : Fin n) (a : Fin n → ℝ) :
    resetProjection u * Matrix.diagonal a * (resetProjection u).transpose =
      Matrix.diagonal (fun v => if v = u then 0 else a v) := by
  rw [resetProjection_transpose]
  simp only [resetProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  by_cases h : v = u <;> simp [h]

theorem counterError_contract_matrix {n : ℕ} (s : RefreshState n) (u : Fin n)
    (flag : Bool) (x : ℝ) :
    counterError (contract u flag false x s) =
      resetProjection u * counterError s * (resetProjection u).transpose +
        Matrix.diagonal (fun v => counterDrawIncrement s u v x) := by
  unfold counterError
  rw [resetProjection_diagonal, Matrix.diagonal_add]
  congr 1
  funext v
  exact contract_counter_error_entry s u v flag x

/-- The predictable bound for the diagonal second moment has exactly the same
reset-and-add recurrence as the true counter, multiplied by the degree cap. -/
theorem trueCounter_contract_variance_matrix {n : ℕ} (s : RefreshState n) (u : Fin n)
    (flag : Bool) (x Δ : ℝ) :
    Matrix.diagonal (fun v => Δ * (contract u flag false x s).trueCounter v) =
      resetProjection u * Matrix.diagonal (fun v => Δ * s.trueCounter v) *
          (resetProjection u).transpose +
        Matrix.diagonal (fun v => if v = u then 0 else Δ * (multiplicity s.live u.val v.val : ℝ)) := by
  rw [resetProjection_diagonal, Matrix.diagonal_add]
  congr 1
  funext v
  by_cases h : v = u
  · simp [contract, h]
  · simp [contract, h, mul_add]

end AdaptiveRefresh.Main

open scoped Matrix.Norms.L2Operator

namespace AdaptiveRefresh.Main

def adjacencyEdge (n : ℕ) (e : Edge) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if (e.u = a.val ∧ e.v = b.val) ∨ (e.v = a.val ∧ e.u = b.val) then 1 else 0

def adjacencyEdgeDiagonal (n : ℕ) (e : Edge) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun a => if a.val = e.u ∨ a.val = e.v then 1 else 0)

theorem adjacencyEdge_symm (n : ℕ) (e : Edge) : (adjacencyEdge n e).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, adjacencyEdge]
  congr 1
  exact propext (by tauto)

theorem adjacency_nil (n : ℕ) : adjacency n [] = 0 := by
  ext a b
  simp [adjacency, pairWeights, SpectralSparsify.Sampling.adjMat]

theorem adjacency_append (n : ℕ) (G H : Graph) :
    adjacency n (G ++ H) = adjacency n G + adjacency n H := by
  ext a b
  simp [adjacency, pairWeights, SpectralSparsify.Sampling.adjMat]

theorem adjacency_single_edge (n : ℕ) (e : Edge) :
    adjacency n [e] = e.weight • adjacencyEdge n e := by
  ext a b
  simp only [adjacency, SpectralSparsify.Sampling.adjMat, Matrix.of_apply, pairWeights,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    adjacencyEdge, Matrix.smul_apply, smul_eq_mul]
  split <;> simp

theorem adjacency_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    adjacency n G = adjacency n H := by
  ext a b
  change (G.map _).sum = (H.map _).sum
  exact (h.map _).sum_eq

theorem adjacency_resetProjection {n : ℕ} (u : Fin n) (G : Graph) :
    adjacency n (removeIncident G u.val) =
      resetProjection u * adjacency n G * (resetProjection u).transpose := by
  rw [resetProjection_transpose]
  ext a b
  simp only [resetProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (List.map _ (removeIncident G u.val)).sum =
    (if a = u then 0 else 1) * (List.map _ G).sum * (if b = u then 0 else 1)
  by_cases ha : a = u
  · subst a
    rw [if_pos rfl, zero_mul, zero_mul]
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    have h := (List.mem_filter.mp he).2
    have hu : e.u ≠ u.val ∧ e.v ≠ u.val := of_decide_eq_true h
    simp [hu.1, hu.2]
  · by_cases hb : b = u
    · subst b
      rw [if_pos rfl, mul_zero]
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
      have h := (List.mem_filter.mp he).2
      have hu : e.u ≠ u.val ∧ e.v ≠ u.val := of_decide_eq_true h
      simp [hu.1, hu.2]
    · have ha' : a.val ≠ u.val := fun h => ha (Fin.ext h)
      have hb' : b.val ≠ u.val := fun h => hb (Fin.ext h)
      rw [if_neg ha, if_neg hb, one_mul, mul_one]
      induction G with
      | nil => rfl
      | cons e G ih =>
        simp only [removeIncident, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
        by_cases h : e.u ≠ u.val ∧ e.v ≠ u.val
        · simp [h]
          simpa using ih
        · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, if_false]
          rw [ih]
          have h0 : ¬((e.u = a.val ∧ e.v = b.val) ∨ (e.v = a.val ∧ e.u = b.val)) := by
            rintro (⟨hu,hv⟩ | ⟨hv,hu⟩)
            all_goals exact h ⟨by rwa [hu], by rwa [hv]⟩
          simp [h0]

theorem adjacencyEdge_as_single {n : ℕ} (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    let a : Fin n := ⟨e.u, hu⟩
    let b : Fin n := ⟨e.v, hv⟩
    adjacencyEdge n e = Matrix.single a b 1 + Matrix.single b a 1 := by
  dsimp only
  ext i j
  simp only [adjacencyEdge, Matrix.add_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff]
  by_cases hi : e.u = i.val <;> by_cases hj : e.v = j.val <;>
    by_cases hk : e.v = i.val <;> by_cases hl : e.u = j.val <;>
    simp_all [eq_comm]

theorem adjacencyEdge_square {n : ℕ} (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    adjacencyEdge n e * adjacencyEdge n e = adjacencyEdgeDiagonal n e := by
  classical
  let a : Fin n := ⟨e.u, hu⟩
  let b : Fin n := ⟨e.v, hv⟩
  have hab : a ≠ b := fun h => hne (Fin.ext_iff.mp h)
  have hba : b ≠ a := Ne.symm hab
  have h := adjacencyEdge_as_single e hu hv hne
  change adjacencyEdge n e = Matrix.single a b 1 + Matrix.single b a 1 at h
  rw [h, add_mul, mul_add, mul_add]
  simp only [Matrix.single_mul_single_of_ne (1 : ℝ) a b a hba (1 : ℝ),
    Matrix.single_mul_single_of_ne (1 : ℝ) b a b hab (1 : ℝ),
    Matrix.single_mul_single_same, mul_one, zero_add, add_zero,
    ← Matrix.diagonal_single, Matrix.diagonal_add]
  unfold adjacencyEdgeDiagonal
  congr 1
  funext v
  have ha : (v.val = e.u) ↔ v = a := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hb : (v.val = e.v) ↔ v = b := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases hva : v = a <;> by_cases hvb : v = b
  · exact (hab (hva.symm.trans hvb)).elim
  all_goals simp [Pi.single_apply, ha, hb, hva, hvb, hab, hba, a, b, hne, Ne.symm hne]

theorem adjacencyEdge_opNorm_le_one {n : ℕ} (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    opNorm (adjacencyEdge n e) ≤ 1 := by
  change ‖adjacencyEdge n e‖ ≤ 1
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (adjacencyEdge n e)
  have hs : (adjacencyEdge n e).conjTranspose = adjacencyEdge n e := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact adjacencyEdge_symm n e
  rw [hs, adjacencyEdge_square e hu hv hne, adjacencyEdgeDiagonal, Matrix.l2_opNorm_diagonal] at h
  have hb : ‖(fun a : Fin n => if a.val = e.u ∨ a.val = e.v then (1 : ℝ) else 0)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)).mpr
      (fun a => by split <;> simp)
  nlinarith [norm_nonneg (adjacencyEdge n e)]

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

noncomputable def counterRunControl {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := refreshRun n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))

noncomputable def counterRepairInput {n : ℕ} (s : RefreshState n) (id : Option ℕ) :
    RefreshState n :=
  match id with
  | none => s
  | some id => counterWithDeletion s id

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

/-- The operation at a contraction, recorded without its random draws. A deletion
carries its original edge index, so the alphabet is finite even for arbitrary identities. -/
abbrev RefreshTranscriptOp (n m : ℕ) := Fin m ⊕ (Fin n × Bool)

/-- All pending samples have been executed at a transcript boundary. Each live
edge is tagged with the tape position of its last sample. -/
structure RefreshReplay where
  live : Graph
  tags : List (Edge × ℕ)
  next : ℕ

def RefreshReplay.initial (G : Graph) : RefreshReplay :=
  ⟨G, G.zipIdx, G.length⟩

def RefreshReplay.vertex {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length) : ℕ :=
  match op with
  | .inl k => G[k].u
  | .inr (v, _) => v

def RefreshReplay.isDegree {n m : ℕ} : RefreshTranscriptOp n m → Bool
  | .inl _ => false
  | .inr (_, counter) => !counter

def RefreshReplay.afterDeletion {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : Graph :=
  match op with
  | .inl k => s.live.filter (fun e => e.id ≠ G[k].id)
  | .inr _ => s.live

def onVertex (u : ℕ) (e : Edge) : Bool := decide (e.u = u ∨ e.v = u)

/-- A contraction uses the next tape cell. Its sampling batch begins one cell later. -/
def RefreshReplay.step {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : RefreshReplay :=
  let u := vertex G op
  let live := afterDeletion G op s
  let batch := incident live u
  ⟨live, s.tags.filter (fun e => !onVertex u e.1) ++ batch.zipIdx (s.next + 1),
    s.next + 1 + batch.length⟩

def RefreshReplay.coordinates (s : RefreshReplay) : Finset ℕ :=
  (s.tags.map Prod.snd).toFinset

def RefreshReplay.degreeBlock {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : Finset ℕ :=
  (s.tags.filter (fun e => onVertex (vertex G op) e.1) |>.map Prod.snd).toFinset

def RefreshReplay.degreeBlocks {n : ℕ} (G : Graph) :
    List (RefreshTranscriptOp n G.length) → RefreshReplay → List (Finset ℕ)
  | [], _ => []
  | op :: ops, s =>
    let rest := degreeBlocks G ops (step G op s)
    if isDegree op then degreeBlock G op s :: rest else rest

open RefreshReplay

private theorem zipIdx_bounds {A : Type*} {xs : List A} {start : ℕ}
    {e : A × ℕ} (he : e ∈ xs.zipIdx start) :
    start ≤ e.2 ∧ e.2 < start + xs.length := by
  exact ⟨List.le_snd_of_mem_zipIdx he, by simpa [Nat.add_comm] using List.snd_lt_of_mem_zipIdx he⟩

private theorem coordinates_lt_iff (s : RefreshReplay) :
    (∀ k ∈ s.coordinates, k < s.next) ↔ ∀ e ∈ s.tags, e.2 < s.next := by
  simp only [coordinates, List.mem_toFinset, List.mem_map]
  exact ⟨fun h e he => h e.2 ⟨e, he, rfl⟩, fun h k ⟨e, he, hk⟩ => hk ▸ h e he⟩

theorem RefreshReplay.initial_coordinates_lt (G : Graph) :
    ∀ k ∈ (initial G).coordinates, k < (initial G).next := by
  rw [coordinates_lt_iff]
  intro e he
  simpa [initial] using (zipIdx_bounds he).2

theorem RefreshReplay.step_coordinates_lt {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hs : ∀ k ∈ s.coordinates, k < s.next) :
    ∀ k ∈ (step G op s).coordinates, k < (step G op s).next := by
  rw [coordinates_lt_iff] at hs ⊢
  intro e he
  simp only [step, List.mem_append, List.mem_filter] at he ⊢
  rcases he with ⟨he, _⟩ | he
  · have := hs e he
    omega
  · exact (zipIdx_bounds he).2

theorem RefreshReplay.degreeBlock_subset {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay) :
    degreeBlock G op s ⊆ s.coordinates := by
  intro k hk
  simp only [degreeBlock, coordinates, List.mem_toFinset, List.mem_map, List.mem_filter] at hk ⊢
  obtain ⟨e, ⟨he, _⟩, rfl⟩ := hk
  exact ⟨e, he, rfl⟩

private theorem retained_of_step {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay) {k : ℕ}
    (hk : k < s.next) (hm : k ∈ (step G op s).coordinates) :
    ∃ e ∈ s.tags, onVertex (vertex G op) e.1 = false ∧ e.2 = k := by
  simp only [coordinates, step, List.mem_toFinset, List.mem_map, List.mem_append,
    List.mem_filter] at hm
  obtain ⟨e, h, rfl⟩ := hm
  rcases h with ⟨he, hu⟩ | he
  · exact ⟨e, he, by simpa using hu, rfl⟩
  · have := (zipIdx_bounds he).1
    omega

/-- A tape coordinate removed by a repair test cannot appear in any later test. -/
theorem RefreshReplay.past_coordinates_of_degreeBlocks {n : ℕ} (G : Graph)
    (ops : List (RefreshTranscriptOp n G.length)) (s : RefreshReplay) {k : ℕ}
    (hk : k < s.next) (block : Finset ℕ) (hb : block ∈ degreeBlocks G ops s)
    (hm : k ∈ block) : k ∈ s.coordinates := by
  induction ops generalizing s with
  | nil => simp [degreeBlocks] at hb
  | cons op ops ih =>
    rw [degreeBlocks] at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | ht
      · exact degreeBlock_subset G op s hm
      · have hk' : k < (step G op s).next := by simp [step]; omega
        obtain ⟨e, he, _, rfl⟩ := retained_of_step G op s hk (ih _ hk' ht)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    · have hk' : k < (step G op s).next := by simp [step]; omega
      obtain ⟨e, he, _, rfl⟩ := retained_of_step G op s hk (ih _ hk' hb)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem RefreshReplay.step_tags_nodup {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hs : ∀ k ∈ s.coordinates, k < s.next) (huniq : (s.tags.map Prod.snd).Nodup) :
    ((step G op s).tags.map Prod.snd).Nodup := by
  simp only [step, List.map_append]
  refine List.nodup_append'.mpr ⟨?_, ?_, ?_⟩
  · exact huniq.sublist ((List.filter_sublist).map Prod.snd)
  · simp [List.nodup_range']
  · intro k hk hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain ⟨f, hf, hfEq⟩ := List.mem_map.mp hf
    have he' := (coordinates_lt_iff s).mp hs e (List.mem_filter.mp he).1
    have hf' := (zipIdx_bounds hf).1
    omega

/-- Distinct degree-repair tests in a fixed transcript inspect disjoint tape coordinates. -/
theorem RefreshReplay.pairwise_degreeBlocks {n : ℕ} (G : Graph)
    (ops : List (RefreshTranscriptOp n G.length)) (s : RefreshReplay)
    (hs : ∀ k ∈ s.coordinates, k < s.next)
    (huniq : (s.tags.map Prod.snd).Nodup) :
    (degreeBlocks G ops s).Pairwise Disjoint := by
  induction ops generalizing s with
  | nil => simp [degreeBlocks]
  | cons op ops ih =>
    have hstep := step_coordinates_lt G op s hs
    have hu := step_tags_nodup G op s hs huniq
    rw [degreeBlocks]
    split
    · refine List.pairwise_cons.mpr ⟨?_, ih _ hstep hu⟩
      intro block hb
      rw [Finset.disjoint_left]
      intro k ha hk
      have hkp := hs k (degreeBlock_subset G op s ha)
      have hkp' : k < (step G op s).next := by simp [step]; omega
      obtain ⟨f, hf, hf', hfk⟩ := retained_of_step G op s hkp
        (past_coordinates_of_degreeBlocks G ops (step G op s) hkp' block hb hk)
      simp only [degreeBlock, List.mem_toFinset, List.mem_map, List.mem_filter] at ha
      obtain ⟨e, ⟨he, he'⟩, hek⟩ := ha
      have hEq := List.inj_on_of_nodup_map huniq he hf (hek.trans hfk.symm)
      simp [hEq, hf'] at he'
    · exact ih _ hstep hu

theorem RefreshReplay.initial_pairwise_degreeBlocks {n : ℕ} (G : Graph)
    (ops : List (RefreshTranscriptOp n G.length)) :
    (degreeBlocks G ops (initial G)).Pairwise Disjoint :=
  pairwise_degreeBlocks G ops (initial G) (initial_coordinates_lt G) (List.nodup_zipIdx_map_snd G)

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

/-- Deterministic edge samples at successive analytical tape indices. -/
noncomputable def sampledBatch (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (edges : Graph) : Graph := by
  classical
  exact ((edges.zipIdx k).filter (fun e => ω e.2 < p)).map
    (fun e => {e.1 with weight := p⁻¹})

private theorem sampledBatch_cons (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (e : Edge) (es : Graph) :
    sampledBatch p ω k (e :: es) =
      (if ω k < p then [{e with weight := p⁻¹}] else []) ++ sampledBatch p ω (k + 1) es := by
  classical
  by_cases h : ω k < p <;> simp [sampledBatch, List.zipIdx_cons, h]

/-- Observables needed when matching actual sampling steps to a fixed transcript. -/
structure RefreshBoundary {n : ℕ} (initial final : RefreshState n) (sampled : Graph) : Prop where
  stopped : final.stopped = false
  pending : final.pending = []
  live : final.live = initial.live
  sparsifier : final.H = initial.H ++ sampled
  refreshes : final.refreshes = initial.refreshes
  counterRepairs : final.counterRepairs = initial.counterRepairs
  deletions : final.deletions = initial.deletions

/-- The machine consumes consecutive tape entries until its pending list is empty.
There is no call to the repair or deletion rules during this interval. -/
theorem refreshRun_flushPending (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (edges : Graph) (hpending : (refreshRun n G η t exact S ω i).pending = edges)
    (hstop : (refreshRun n G η t exact S ω i).stopped = false) :
    RefreshBoundary
      (refreshRun n G η t exact S ω i)
      (refreshRun n G η t exact S ω (i + edges.length))
      (sampledBatch (samplingRate η (initialMaxDegree n G) G.length) ω i edges) := by
  classical
  induction edges generalizing i with
  | nil =>
    simpa [sampledBatch] using (show RefreshBoundary
      (refreshRun n G η t exact S ω i) (refreshRun n G η t exact S ω i) [] from
      ⟨hstop, hpending, rfl, by simp, rfl, rfl, rfl⟩)
  | cons e es ih =>
    let s := refreshRun n G η t exact S ω i
    let u := refreshRun n G η t exact S ω (i + 1)
    let p := samplingRate η (initialMaxDegree n G) G.length
    let head : Graph := if ω i < p then [{e with weight := p⁻¹}] else []
    have hUpdate : u.pending = es ∧ u.stopped = false ∧ u.live = s.live ∧
        u.H = s.H ++ head ∧ u.refreshes = s.refreshes ∧
        u.counterRepairs = s.counterRepairs ∧ u.deletions = s.deletions := by
      have hEq : u = refreshStep n G η t exact S ω i s := rfl
      rw [hEq]
      change s.pending = e :: es at hpending
      change s.stopped = false at hstop
      simp only [refreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpending]
      by_cases h : ω i < p <;> simp [p, head, h, hstop]
    rcases hUpdate with ⟨hpend, hst, hlive, hH, hr, hc, hd⟩
    have tail := ih (i + 1) hpend hst
    rw [List.length_cons, show i + (es.length + 1) = (i + 1) + es.length by omega]
    rw [sampledBatch_cons]
    exact ⟨tail.stopped, tail.pending, tail.live.trans hlive,
      by rw [tail.sparsifier, hH, List.append_assoc], tail.refreshes.trans hr,
      tail.counterRepairs.trans hc, tail.deletions.trans hd⟩

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

open RefreshReplay

/-- Reconstruct the sparsifier from the last sample coordinate of each live edge. -/
noncomputable def RefreshReplay.sparsifier (p : ℝ) (ω : ℕ → ℝ) (s : RefreshReplay) : Graph := by
  classical
  exact (s.tags.filter (fun e => ω e.2 < p)).map (fun e => {e.1 with weight := p⁻¹})

theorem RefreshReplay.initial_sparsifier (p : ℝ) (ω : ℕ → ℝ) (G : Graph) :
    sparsifier p ω (initial G) = sampledBatch p ω 0 G := rfl

theorem RefreshReplay.step_sparsifier {n : ℕ} (p : ℝ) (ω : ℕ → ℝ)
    (G : Graph) (op : RefreshTranscriptOp n G.length) (s : RefreshReplay) :
    sparsifier p ω (step G op s) =
      removeIncident (sparsifier p ω s) (vertex G op) ++
        sampledBatch p ω (s.next + 1) (incident (afterDeletion G op s) (vertex G op)) := by
  classical
  simp only [sparsifier, step, List.filter_append, List.map_append, sampledBatch]
  congr 1
  unfold removeIncident
  rw [List.filter_map]
  simp only [List.filter_filter]
  congr 2
  funext e
  rcases e with ⟨e, k⟩
  simp only [Function.comp_apply, onVertex]
  by_cases hx : ω k < p <;> by_cases hu : e.u = vertex G op <;>
    by_cases hv : e.v = vertex G op <;> simp [hx, hu, hv]

/-- The retained edges agree with the live graph when edge tags are read without indices. -/
theorem RefreshReplay.step_tags_perm {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hlive : (s.tags.map Prod.fst).Perm s.live)
    (hdel : removeIncident s.live (vertex G op) =
      removeIncident (afterDeletion G op s) (vertex G op)) :
    ((step G op s).tags.map Prod.fst).Perm (step G op s).live := by
  let u := vertex G op
  let live := afterDeletion G op s
  have hfilter :
      (s.tags.filter (fun e => !onVertex u e.1)).map Prod.fst =
        removeIncident (s.tags.map Prod.fst) u := by
    unfold removeIncident
    rw [List.filter_map]
    congr 2
    funext e
    simp only [Function.comp_apply, onVertex]
    by_cases hu : e.1.u = u <;> by_cases hv : e.1.v = u <;> simp [hu, hv]
  have hpartition : (removeIncident live u ++ incident live u).Perm live := by
    have h₁ : removeIncident live u = live.filter (fun e => !onVertex u e) := by
      unfold removeIncident
      congr 1
      funext e
      by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv, onVertex]
    have h₂ : incident live u = live.filter (onVertex u) := rfl
    rw [h₁, h₂]
    simpa only [Bool.not_not] using List.filter_append_perm (fun e => !onVertex u e) live
  change ((s.tags.filter (fun e => !onVertex u e.1) ++
      (incident live u).zipIdx (s.next + 1)).map Prod.fst).Perm live
  simp only [List.map_append]
  rw [hfilter, List.zipIdx_map_fst]
  have hh := (hlive.filter (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)))
  change (removeIncident (s.tags.map Prod.fst) u).Perm (removeIncident s.live u) at hh
  rw [hdel] at hh
  exact (hh.append_right _).trans hpartition

/-- In a valid replay the degree test uses exactly one coordinate per live incident edge. -/
theorem RefreshReplay.degreeBlock_card {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hlive : (s.tags.map Prod.fst).Perm s.live)
    (huniq : (s.tags.map Prod.snd).Nodup) :
    (degreeBlock G op s).card = (incident s.live (vertex G op)).length := by
  let pred := onVertex (vertex G op)
  have hfilter := hlive.filter pred
  rw [List.filter_map] at hfilter
  change ((s.tags.filter (fun e => pred e.1)).map Prod.fst).Perm (incident s.live (vertex G op)) at hfilter
  have hcard := hfilter.length_eq
  rw [List.length_map] at hcard
  have hsub := (List.filter_sublist (p := fun e : Edge × ℕ => pred e.1) (l := s.tags)).map Prod.snd
  unfold degreeBlock
  rw [List.toFinset_card_of_nodup (huniq.sublist hsub), List.length_map]
  exact hcard

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

open RefreshReplay

def refreshOpDeletes {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 1
  | .inr _ => 0

def refreshOpCounters {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 0
  | .inr (_, b) => if b then 1 else 0

structure RecordedRefresh {n : ℕ} (G : Graph) (η : ℝ) (s u : RefreshState n)
    (op : RefreshTranscriptOp n G.length) : Prop where
  live : u.live = afterDeletion G op ⟨s.live, [], 0⟩
  sparsifier : u.H = removeIncident s.H (vertex G op)
  pending : u.pending = incident u.live (vertex G op)
  stopped : u.stopped = false
  refreshes : u.refreshes = s.refreshes + 1
  deletions : u.deletions = s.deletions + refreshOpDeletes op
  counterRepairs : u.counterRepairs = s.counterRepairs + refreshOpCounters op
  degreeTest : ∀ v : Fin n, isDegree op = true → v.val = vertex G op →
    η * initialMaxDegree n G / 2 < |degree n s.H v - degree n s.live v|

private theorem degreeChoice_degreeTest {n : ℕ} (η Δ : ℝ) (s : RefreshState n)
    (v : Fin n) (h : degreeChoice η Δ s = some v) :
    η * Δ / 2 < |degree n s.H v - degree n s.live v| := by
  classical
  unfold degreeChoice at h
  have hm := List.mem_of_head? h
  exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- When a pending batch has finished, the next step either stops or records exactly
one contraction. The recorded deletion index refers to the initial edge list. -/
theorem refreshStep_recorded {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hstop : s.stopped = false) (hpend : s.pending = [])
    (hsub : s.live.Sublist G) :
    let u := refreshStep n G η t false S ω i s
    (u = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s u op ∧ (refreshOpDeletes op = 1 → s.deletions < t) := by
  classical
  dsimp only
  simp only [refreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpend]
  cases hc : counterChoice (initialMaxDegree n G) false s with
  | some v =>
    refine Or.inr ⟨.inr (v, true), ?_, by simp [refreshOpDeletes]⟩
    constructor <;> simp [vertex, afterDeletion, isDegree,
      contract, hstop, refreshOpDeletes, refreshOpCounters]
  | none =>
    cases hv : degreeChoice η (initialMaxDegree n G) s with
    | some v =>
      refine Or.inr ⟨.inr (v, false), ?_, by simp [refreshOpDeletes]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp [vertex, afterDeletion, isDegree, contract, hstop,
        refreshOpDeletes, refreshOpCounters]
      intro w hw
      have he : w = v := Fin.ext hw
      subst w
      exact degreeChoice_degreeTest η (initialMaxDegree n G) s v hv
    | none =>
      by_cases hd : t ≤ s.deletions
      · simp [hd, hpend]
      · simp only [hd, ↓reduceIte]
        generalize hresp : S (s.history.1 ++ [s.H.length] ++
          s.H.flatMap (fun e => [e.id, e.u, e.v]), s.history.2.1 ++ s.H.map Edge.weight,
          s.history.2.2) = response
        rcases response with ⟨cmd, reals⟩
        rcases cmd with _ | ⟨tag, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        swap
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨id, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        rcases reals with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        simp only [Nat.zero_add]
        cases hfind : s.live.find? (fun e => e.id = id) with
        | none => simp [hfind, hpend]
        | some e =>
          by_cases hu : e.u < n
          · simp only [hfind, hu, ↓reduceDIte]
            have hm : e ∈ G := hsub.subset (List.mem_of_find?_eq_some hfind)
            have heid : e.id = id := by simpa using List.find?_some hfind
            obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
            refine Or.inr ⟨.inl ⟨k, hk⟩, ?_, fun _ => Nat.lt_of_not_ge hd⟩
            constructor <;> simp [vertex, afterDeletion, he, heid, isDegree, contract,
              hstop, refreshOpDeletes, refreshOpCounters]
          · simp [hfind, hu, hpend]

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

open RefreshReplay

/-- Agreement between an analytical run at a batch boundary and a fixed transcript. -/
structure ReplayAgrees {n : ℕ} (p : ℝ) (ω : ℕ → ℝ) (q : RefreshReplay)
    (s : RefreshState n) : Prop where
  stopped : s.stopped = false
  pending : s.pending = []
  live : s.live = q.live
  sparsifier : s.H = RefreshReplay.sparsifier p ω q

theorem replayAgrees_initial (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω (initial G)
      (refreshRun n G η t false S ω (initial G).next) := by
  have h := refreshRun_flushPending n G η t false S ω 0 G rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [initial] using h.stopped
  · simpa [initial] using h.pending
  · simpa [initial, refreshRun] using h.live
  · rw [initial_sparsifier]
    simpa [initial, refreshRun] using h.sparsifier

/-- A recorded contraction and its pending samples preserve replay agreement.
The count fields advance by the recorded operation. -/
theorem replayAgrees_step (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (q : RefreshReplay)
    (op : RefreshTranscriptOp n G.length)
    (h : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next))
    (ho : RecordedRefresh G η (refreshRun n G η t false S ω q.next)
      (refreshRun n G η t false S ω (q.next + 1)) op) :
    let s := refreshRun n G η t false S ω q.next
    let u := refreshRun n G η t false S ω (step G op q).next
    ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω (step G op q) u ∧
      u.refreshes = s.refreshes + 1 ∧
      u.deletions = s.deletions + refreshOpDeletes op ∧
      u.counterRepairs = s.counterRepairs + refreshOpCounters op := by
  let p := samplingRate η (initialMaxDegree n G) G.length
  let s := refreshRun n G η t false S ω q.next
  let v := refreshRun n G η t false S ω (q.next + 1)
  let batch := incident (afterDeletion G op q) (vertex G op)
  have hvLive : v.live = afterDeletion G op q := by
    change v.live = _
    rw [ho.live, h.live]
    cases op <;> rfl
  have hvpend : v.pending = batch := ho.pending.trans (congrArg (fun g => incident g (vertex G op)) hvLive)
  have flush := refreshRun_flushPending n G η t false S ω (q.next + 1) batch hvpend ho.stopped
  refine ⟨⟨flush.stopped, flush.pending, flush.live.trans hvLive, ?_⟩,
    flush.refreshes.trans ho.refreshes, flush.deletions.trans ho.deletions,
    flush.counterRepairs.trans ho.counterRepairs⟩
  change (refreshRun n G η t false S ω (q.next + 1 + batch.length)).H =
    RefreshReplay.sparsifier p ω (step G op q)
  rw [flush.sparsifier, ho.sparsifier, h.sparsifier, step_sparsifier]

theorem RefreshReplay.step_live_sublist {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (q : RefreshReplay) (h : q.live.Sublist G) :
    (step G op q).live.Sublist G := by
  cases op with
  | inl k => exact List.filter_sublist.trans h
  | inr op => exact h

/-- A deletion is incident to its mandatory refresh vertex. With unique edge ids,
deleting it before refreshing does not affect the nonincident part of the graph. -/
theorem RefreshReplay.afterDeletion_removeIncident {n : ℕ}
    (G : Graph) (op : RefreshTranscriptOp n G.length) (q : RefreshReplay)
    (hG : ValidGraph n G) (hsub : q.live.Sublist G) :
    removeIncident q.live (vertex G op) =
      removeIncident (afterDeletion G op q) (vertex G op) := by
  cases op with
  | inr pair => rfl
  | inl i =>
    simp only [afterDeletion, vertex, removeIncident, List.filter_filter]
    apply List.filter_congr
    intro e he
    by_cases hid : e.id = G[i].id
    · have hEq : e = G[i] :=
        List.inj_on_of_nodup_map hG.1 (hsub.subset he) (List.getElem_mem i.isLt) hid
      simp [hEq]
    · simp [show e.id ≠ G[i.val].id from hid]

/-- At every replay boundary the edge tags exhaust exactly the current live edges. -/
theorem RefreshReplay.step_tags_perm_of_valid {n : ℕ}
    (G : Graph) (op : RefreshTranscriptOp n G.length) (q : RefreshReplay)
    (hG : ValidGraph n G) (hsub : q.live.Sublist G) (hperm : (q.tags.map Prod.fst).Perm q.live) :
    ((step G op q).tags.map Prod.fst).Perm (step G op q).live :=
  step_tags_perm G op q hperm (afterDeletion_removeIncident G op q hG hsub)

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

/-- The first index whose state fails at least one of the three continuation checks,
or the end of the finite analysis horizon. -/
noncomputable def counterBarrier {State : Type*} (run : ℕ → State) (N : ℕ)
    (before active withinBudget : State → Prop) : ℕ := by
  classical
  exact Nat.findGreatest (fun i =>
    ∀ j < i, withinBudget (run j) ∧ before (run j) ∧ active (run j)) N

/-- If a tight error bound prevents budget crossing, establishing it up to the first
barrier suffices throughout the relevant horizon. -/
theorem counterBarrier_lift {State : Type*} (run : ℕ → State) (N : ℕ)
    (before active withinBudget accurate : State → Prop)
    (hBefore : ∀ j i, j ≤ i → before (run i) → before (run j))
    (hAbsorb : ∀ j i, j ≤ i → ¬ active (run j) → run i = run j)
    (hBudget : ∀ i, accurate (run i) → withinBudget (run i))
    (hAccurate : ∀ i ≤ counterBarrier run N before active withinBudget, accurate (run i)) :
    ∀ i ≤ N, before (run i) → accurate (run i) := by
  classical
  let P : ℕ → Prop := fun i => ∀ j < i,
    withinBudget (run j) ∧ before (run j) ∧ active (run j)
  let k := counterBarrier run N before active withinBudget
  have hPrior : P k := by
    change P (Nat.findGreatest P N)
    exact Nat.findGreatest_spec (Nat.zero_le N) (show P 0 by simp [P])
  intro i hi hbefore
  by_cases hik : i ≤ k
  · exact hAccurate i hik
  · have hik' : k < i := Nat.lt_of_not_ge hik
    have hkAcc := hAccurate k le_rfl
    have hkInactive : ¬ active (run k) := by
      intro hkActive
      have hNext : P (k + 1) := by
        intro j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
        · exact hPrior j hjk
        · exact ⟨hBudget k hkAcc, hBefore k i (Nat.le_of_lt hik') hbefore, hkActive⟩
      have hMax : k + 1 ≤ k := by
        change k + 1 ≤ Nat.findGreatest P N
        exact Nat.le_findGreatest (by omega) hNext
      omega
    rwa [hAbsorb k i (Nat.le_of_lt hik') hkInactive]

/-- Before the barrier, continuation succeeds at every preceding index. -/
theorem counterBarrier_previous {State : Type*} (run : ℕ → State) (N : ℕ)
    (before active withinBudget : State → Prop) {i : ℕ}
    (hi : i < counterBarrier run N before active withinBudget) :
    withinBudget (run i) ∧ before (run i) ∧ active (run i) := by
  classical
  let P : ℕ → Prop := fun i => ∀ j < i,
    withinBudget (run j) ∧ before (run j) ∧ active (run j)
  have h : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec (Nat.zero_le N) (show P 0 by simp [P])
  exact h i hi

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main
open RefreshReplay

private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

private lemma two_le_length_of_samplingContext {n : ℕ} {G : Graph} {η : ℝ}
    (hctx : SamplingContext n G η) : 2 ≤ G.length := by
  have hp_pos : 0 < samplingRate η (initialMaxDegree n G) G.length := hctx.2.2.2.2.2.2.2.1
  have hlog_ne : Real.log G.length ≠ 0 := by
    intro h0
    simp [samplingRate, h0] at hp_pos
  by_contra hm_lt
  have hm_le1 : G.length ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with h0 | h1
  · simp [h0] at hlog_ne
  · simp [h1] at hlog_ne

private lemma length_filter_ne_lt {l : List Edge} {e : Edge} {id : ℕ}
    (hfind : l.find? (fun x => x.id = id) = some e) :
    (l.filter (fun x => x.id ≠ id)).length + 1 ≤ l.length := by
  have he_mem : e ∈ l := List.mem_of_find?_eq_some hfind
  have he_id : e.id = id := by simpa using List.find?_some hfind
  induction l with
  | nil => cases he_mem
  | cons a as ih =>
    simp only [List.mem_cons] at he_mem
    by_cases ha : a.id = id
    · simp only [List.filter_cons, ne_eq, ha, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      have hle := List.length_filter_le (fun x : Edge => decide ¬x.id = id) as
      omega
    · rcases he_mem with rfl | has
      · exact False.elim (ha he_id)
      · have hfind' : as.find? (fun x => x.id = id) = some e := by
          simpa [List.find?_cons, ha] using hfind
        have ih' := ih hfind' has
        simp only [ne_eq] at ih'
        simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons]
        omega

private lemma refreshRun_eq_min_length (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    refreshRun n G η t false S ω i = refreshRun n G η (min t G.length) false S ω i ∧
      (refreshRun n G η t false S ω i).deletions +
        (refreshRun n G η t false S ω i).live.length ≤ G.length ∧
      (refreshRun n G η t false S ω i).live.Sublist G := by
  induction i with
  | zero =>
    simp [refreshRun]
  | succ i ih =>
    rcases ih with ⟨ih_eq, ih_del, ih_live⟩
    dsimp only [refreshRun]
    rw [← ih_eq]
    set s := refreshRun n G η t false S ω i
    dsimp only [refreshStep]
    by_cases hstop : s.stopped = true
    · simp [hstop, ih_del, ih_live]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        simp [ih_del, ih_live]
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only [contract]
          exact ⟨rfl, ih_del, ih_live⟩
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only [contract]
            exact ⟨rfl, ih_del, ih_live⟩
          | none =>
            dsimp only
            by_cases htm_le : t ≤ G.length
            · rw [min_eq_left htm_le]
              split_ifs with ht
              · exact ⟨rfl, ih_del, ih_live⟩
              · refine ⟨rfl, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live
            · have hmt : min t G.length = G.length := min_eq_right (by omega)
              rw [hmt]
              by_cases hm : G.length ≤ s.deletions
              · have hlive_nil : s.live = [] := by
                  apply List.eq_nil_of_length_eq_zero
                  omega
                simp only [hm, ↓reduceIte]
                by_cases ht : t ≤ s.deletions
                · simp [ht, ih_del, ih_live]
                · simp only [ht, ↓reduceIte]
                  cases S _ with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ⟨rfl, ih_del, ih_live⟩
                    | cons a as =>
                      cases a with
                      | zero => exact ⟨rfl, ih_del, ih_live⟩
                      | succ k =>
                        cases k with
                        | succ _ => exact ⟨rfl, ih_del, ih_live⟩
                        | zero =>
                          cases as with
                          | nil => exact ⟨rfl, ih_del, ih_live⟩
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                              | nil =>
                                rw [hlive_nil] at ih_del ih_live
                                simp only [hlive_nil, List.find?_nil]
                                exact ⟨trivial, by simpa using ih_del, ih_live⟩
              · have ht : ¬ t ≤ s.deletions := by omega
                simp only [hm, ht, ↓reduceIte]
                refine ⟨trivial, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live

private lemma step_count_bound (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hnot : (refreshRun n G η t false S ω i).stopped = false) :
    i + (refreshRun n G η t false S ω i).pending.length ≤
      G.length + (1 + G.length) * (refreshRun n G η t false S ω i).refreshes := by
  induction i with
  | zero =>
    simp [refreshRun]
  | succ i ih =>
    have hprev : (refreshRun n G η t false S ω i).stopped = false := by
      by_contra htrue
      have hst : (refreshRun n G η t false S ω i).stopped = true := by
        cases h : (refreshRun n G η t false S ω i).stopped <;> simp_all
      have hnext : (refreshRun n G η t false S ω (i + 1)).stopped = true := by
        dsimp only [refreshRun, refreshStep]
        simp [hst]
      rw [hnext] at hnot
      cases hnot
    have ih' := ih hprev
    have hlive := (refreshRun_eq_min_length n G η t S ω i).2.2
    dsimp only [refreshRun] at hnot ⊢
    set s := refreshRun n G η t false S ω i
    dsimp only [refreshStep] at hnot ⊢
    simp only [hprev, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
    revert hnot
    cases hpend : s.pending with
    | cons e es =>
      intro _
      rw [hpend] at ih'
      simp only [List.length_cons] at ih' ⊢
      omega
    | nil =>
      rw [hpend] at ih'
      simp only [List.length_nil, add_zero] at ih'
      dsimp only
      cases hcc : counterChoice (initialMaxDegree n G) false s with
      | some u =>
        intro _
        dsimp only [contract]
        have hlen : (incident s.live u.val).length ≤ G.length :=
          le_trans (List.length_filter_le _ _) hlive.length_le
        calc
          (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
          _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
          _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
      | none =>
        dsimp only
        cases hdc : degreeChoice η (initialMaxDegree n G) s with
        | some u =>
          intro _
          dsimp only [contract]
          have hlen : (incident s.live u.val).length ≤ G.length :=
            le_trans (List.length_filter_le _ _) hlive.length_le
          calc
            (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
            _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
            _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
        | none =>
          dsimp only
          split_ifs with hdel
          · intro hnot; simp at hnot
          · cases S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
            | mk fst snd =>
              cases fst with
              | nil => intro hnot; simp at hnot
              | cons a as =>
                cases a with
                | zero => intro hnot; simp at hnot
                | succ k =>
                  cases k with
                  | succ _ => intro hnot; simp at hnot
                  | zero =>
                    cases as with
                    | nil => intro hnot; simp at hnot
                    | cons id bs =>
                      cases bs with
                      | cons _ _ => intro hnot; simp at hnot
                      | nil =>
                        cases snd with
                        | cons _ _ => intro hnot; simp at hnot
                        | nil =>
                          simp only
                          cases s.live.find? (fun e => e.id = id) with
                          | none => intro hnot; simp at hnot
                          | some e =>
                            dsimp only
                            split_ifs with hu
                            · intro hnot
                              dsimp only [contract]
                              have hsub : (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length ≤ G.length :=
                                le_trans (List.length_filter_le _ _)
                                  (le_trans (List.length_filter_le _ _) hlive.length_le)
                              calc
                                (i + 1) + (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length
                                  ≤ i + (1 + G.length) := by omega
                                _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
                                _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
                            · intro hnot; simp at hnot

private theorem refreshStep_bounds {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hsub : s.live.Sublist G) (hdel : s.deletions ≤ t) :
    let u := refreshStep n G η t false S ω i s
    u.live.Sublist G ∧ u.deletions ≤ t ∧ s.refreshes ≤ u.refreshes := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | nil =>
      rcases refreshStep_recorded G η t S ω i s hst hpend hsub with h | ⟨op, ho, hallowed⟩
      · simp [h, hsub, hdel]
      · refine ⟨?_, ?_, by rw [ho.refreshes]; omega⟩
        · rw [ho.live]
          cases op with
          | inl k => exact List.filter_sublist.trans hsub
          | inr _ => exact hsub
        · rw [ho.deletions]
          cases op with
          | inl k => have h := hallowed rfl; simp only [refreshOpDeletes]; omega
          | inr _ => simpa [refreshOpDeletes] using hdel
    | cons _ _ => simp [refreshStep, hst, hpend, hsub, hdel]
  · simp [refreshStep, hst, hsub, hdel]

theorem refreshRun_live_deletion_bounds (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    s.live.Sublist G ∧ s.deletions ≤ t := by
  induction i with
  | zero => simp [refreshRun]
  | succ i ih =>
    exact ⟨(refreshStep_bounds G η t S ω i _ ih.1 ih.2).1,
      (refreshStep_bounds G η t S ω i _ ih.1 ih.2).2.1⟩

theorem refreshRun_refreshes_monotone (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    Monotone (fun i => (refreshRun n G η t false S ω i).refreshes) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := refreshRun_live_deletion_bounds n G η t S ω i
  exact (refreshStep_bounds G η t S ω i _ h.1 h.2).2.2

private theorem refreshRun_eq_of_stopped (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j)
    (h : (refreshRun n G η t false S ω i).stopped = true) :
    refreshRun n G η t false S ω j = refreshRun n G η t false S ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, refreshRun, ih]
    simp [refreshStep, h]

private theorem stepBudget_lt (m : ℕ) (hm : 2 ≤ m) :
    m + (1 + m) * (2 * m + 3) < 8 * m ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  nlinarith

/-- Evaluation before the refresh horizon can be restricted to the first 8m²
analytical steps. After a stop, all later states agree with the stopped state. -/
theorem counterError_beforeHorizon_truncate (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (hctx : SamplingContext n G η)
    (hbefore : BeforeRefreshHorizon G.length (refreshRun n G η t false S ω i)) :
    ∃ j ≤ 8 * G.length ^ 2,
      refreshRun n G η t false S ω j = refreshRun n G η t false S ω i := by
  let N := 8 * G.length ^ 2
  by_cases hi : i ≤ N
  · exact ⟨i, hi, rfl⟩
  · have hNi : N ≤ i := by omega
    have hm : 2 ≤ G.length := two_le_length_of_samplingContext hctx
    have hR : (refreshRun n G η t false S ω i).refreshes ≤ 2 * G.length + 3 := by
      rcases hbefore with h | ⟨h, _⟩ <;> omega
    have hRN : (refreshRun n G η t false S ω N).refreshes ≤ 2 * G.length + 3 :=
      (refreshRun_refreshes_monotone n G η t S ω hNi).trans hR
    have hstop : (refreshRun n G η t false S ω N).stopped = true := by
      cases hs : (refreshRun n G η t false S ω N).stopped
      · have hc := step_count_bound n G η t S ω N hs
        have hd := Nat.mul_le_mul_left (1 + G.length) hRN
        have hb := stepBudget_lt G.length hm
        have hN : N = 8 * G.length ^ 2 := rfl
        omega
      · rfl
    exact ⟨N, le_rfl, (refreshRun_eq_of_stopped n G η t S ω N i hNi hstop).symm⟩

/-- Once the (2m+3)-rd batch has completed, no later state is before the horizon. -/
theorem beforeRefreshHorizon_antitone {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    Antitone (fun i => BeforeRefreshHorizon G.length (refreshRun n G η t false S ω i)) := by
  apply antitone_nat_of_succ_le
  intro i hafter
  let s := refreshRun n G η t false S ω i
  let u := refreshRun n G η t false S ω (i + 1)
  let r := 2 * G.length + 3
  change BeforeRefreshHorizon G.length u at hafter
  change BeforeRefreshHorizon G.length s
  have hMono : s.refreshes ≤ u.refreshes := refreshRun_refreshes_monotone n G η t S ω (Nat.le_succ i)
  have hu : u.refreshes ≤ r := by
    rcases hafter with h | ⟨h, _⟩ <;> dsimp [r] <;> omega
  by_cases hlt : s.refreshes < r
  · exact Or.inl hlt
  · have hEq : s.refreshes = r := by omega
    by_cases hpending : s.pending = []
    · exfalso
      cases hstop : s.stopped
      · have hsub := (refreshRun_live_deletion_bounds n G η t S ω i).1
        have hrec := refreshStep_recorded G η t S ω i s hstop hpending hsub
        change (u = {s with stopped := true}) ∨
          ∃ op, RecordedRefresh G η s u op ∧ (refreshOpDeletes op = 1 → s.deletions < t) at hrec
        rcases hrec with h | ⟨op, h, _⟩
        · rw [h] at hafter
          rcases hafter with hlt' | ⟨_, hne⟩
          · change s.refreshes < r at hlt'
            omega
          · exact hne hpending
        · have hR := h.refreshes
          omega
      · have hSame : u = s := by
          change refreshStep n G η t false S ω i s = s
          simp [refreshStep, hstop]
        rw [hSame] at hafter
        rcases hafter with hlt' | ⟨_, hne⟩
        · exact hlt hlt'
        · exact hne hpending
    · exact Or.inr ⟨hEq, hpending⟩

/-- A locally established bound up to the stopped time suffices to establish
the error bound before the analytical horizon, provided small error prevents a
true-counter crossing. -/
theorem counterStop_lift {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (hctx : SamplingContext n G η)
    (hBudget : ∀ i,
      opNorm (counterError (refreshRun n G η t false S ω i)) ≤ 42 * initialMaxDegree n G * Real.log G.length →
        ∀ v, (refreshRun n G η t false S ω i).trueCounter v ≤ 44 * initialMaxDegree n G * Real.log G.length)
    (hGood : ∀ i ≤ counterStop n G η t S ω,
        opNorm (counterError (refreshRun n G η t false S ω i)) ≤ 42 * initialMaxDegree n G * Real.log G.length) :
    ∀ i, BeforeRefreshHorizon G.length (refreshRun n G η t false S ω i) →
      opNorm (counterError (refreshRun n G η t false S ω i)) ≤ 42 * initialMaxDegree n G * Real.log G.length := by
  let run := refreshRun n G η t false S ω
  let before : RefreshState n → Prop := BeforeRefreshHorizon G.length
  let active (s : RefreshState n) := s.stopped = false
  let within (s : RefreshState n) := ∀ v, s.trueCounter v ≤ 44 * initialMaxDegree n G * Real.log G.length
  let accurate (s : RefreshState n) := opNorm (counterError s) ≤ 42 * initialMaxDegree n G * Real.log G.length
  have hCap : ∀ i ≤ 8 * G.length ^ 2, before (run i) → accurate (run i) := by
    apply counterBarrier_lift run _ before active within accurate
    · intro j i hji
      exact beforeRefreshHorizon_antitone G η t S ω hji
    · intro j i hji hInactive
      have hs : (run j).stopped = true := by
        cases hb : (run j).stopped
        · exact (hInactive hb).elim
        · rfl
      exact refreshRun_eq_of_stopped n G η t S ω j i hji hs
    · exact hBudget
    · intro i hi
      apply hGood i
      have he : counterBarrier run (8 * G.length ^ 2) before active within =
          counterStop n G η t S ω := by
        unfold counterBarrier counterStop
        congr 1 <;> apply Subsingleton.elim
      exact he ▸ hi
  intro i hi
  obtain ⟨j, hj, hEq⟩ := counterError_beforeHorizon_truncate n G η t S ω i hctx hi
  have hb : before (run j) := by
    change BeforeRefreshHorizon G.length (refreshRun n G η t false S ω j)
    rwa [hEq]
  have h := hCap j hj hb
  change opNorm (counterError (refreshRun n G η t false S ω j)) ≤ _ at h
  rwa [hEq] at h

theorem capped_refresh_run_before_and_stops (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ)
    (hcap : ∀ i, (refreshRun n G η (min t G.length) false S ω i).refreshes <
      2 * min t G.length + 3) :
    (∀ i, BeforeRefreshHorizon G.length (refreshRun n G η t false S ω i)) ∧
    (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true := by
  have hm := two_le_length_of_samplingContext hctx
  have hb (i : ℕ) : (refreshRun n G η t false S ω i).refreshes < 2 * G.length + 3 := by
    rw [(refreshRun_eq_min_length n G η t S ω i).1]
    have hi := hcap i
    have ht := min_le_right t G.length
    omega
  refine ⟨fun i => Or.inl (hb i), ?_⟩
  let N := 8 * G.length ^ 2
  change (refreshRun n G η t false S ω N).stopped = true
  cases hs : (refreshRun n G η t false S ω N).stopped
  · have hcount := step_count_bound n G η t S ω N hs
    have hm' := Nat.mul_le_mul_left (1 + G.length) (Nat.le_of_lt (hb N))
    have hlt := stepBudget_lt G.length hm
    omega
  · rfl

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) :
    match counterControl Δ η t s cmd with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True := by
  by_cases hst : s.stopped = true
  · simp [counterControl, hst]
  · cases hpend : s.pending with
    | cons e es => simp [counterControl, hst, hpend]
    | nil =>
      simp only [counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend]
      cases counterChoice Δ false s with
      | some u => trivial
      | none =>
        dsimp only
        cases degreeChoice η Δ s with
        | some u => trivial
        | none =>
          dsimp only
          by_cases ht : t ≤ s.deletions
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            cases cmd with
            | none => trivial
            | some d =>
              dsimp only
              cases s.live.find? (fun e => e.id = d) with
              | none => trivial
              | some e => by_cases hu : e.u < n <;> simp [hu]

theorem counterControl_deletedEndpoint {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) (u : Fin n) (flag : Bool) (id : ℕ)
    (hc : counterControl Δ η t s cmd = .refresh u flag (some id)) :
    ∃ e ∈ s.live, e.id = id ∧ e.u = u.val := by
  unfold counterControl at hc
  split at hc
  · contradiction
  · split at hc
    · contradiction
    · split at hc
      · simp at hc
      · split at hc
        · simp at hc
        · split at hc
          · contradiction
          · split at hc
            · contradiction
            · split at hc
              · contradiction
              · rename_i d _ e he
                split at hc
                · simp only [CounterControl.refresh.injEq, Option.some.injEq] at hc
                  obtain ⟨rfl, _, rfl⟩ := hc
                  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩
                · contradiction

private theorem filter_partition_perm {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter (fun e => !p e)) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    cases h : p e
    · simpa [h] using ih.cons e
    · simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        using (List.perm_middle : (l.filter (fun e => !p e) ++ e :: l.filter p).Perm
          (e :: (l.filter (fun e => !p e) ++ l.filter p))).trans (ih.cons e)

theorem incident_partition_perm (L : Graph) (u : ℕ) :
    (removeIncident L u ++ incident L u).Perm L := by
  have he : (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)) =
      (fun e => !decide (e.u = u ∨ e.v = u)) := by
    funext e
    by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv]
  unfold incident removeIncident
  rw [he]
  exact filter_partition_perm _ _

theorem refreshRun_partition_perm {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    (s.transient ++ s.pending).Perm s.live := by
  induction i with
  | zero => simp [refreshRun]
  | succ i ih =>
    dsimp only at ih ⊢
    let s := refreshRun n G η t false S ω i
    let p := samplingRate η (initialMaxDegree n G) G.length
    let a := counterRunControl (n := n) G η t S i ω
    have hc : refreshRun n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl n G η t S ω i s
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [hc]
    cases ha : a with
    | idle | stop => exact ih
    | sample e es =>
      change (s.transient ++ s.pending).Perm s.live at ih
      rw [ha] at hp
      have he : s.pending = e :: es := hp
      rw [he] at ih
      simpa [applyCounterControl, List.append_assoc] using ih
    | refresh u flag id =>
      cases id <;> exact incident_partition_perm _ _

theorem removeIncident_counterDeletion_eq {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (u : Fin n)
    (b : Bool) (id : Option ℕ)
    (h : counterRunControl (n := n) G η t S i ω = .refresh u b id) :
    let s := refreshRun n G η t false S ω i
    removeIncident (counterRepairInput s id).live u.val = removeIncident s.live u.val := by
  dsimp only
  cases id with
  | none => rfl
  | some id =>
    let s := refreshRun n G η t false S ω i
    have hs := (refreshRun_live_deletion_bounds n G η t S ω i).1
    obtain ⟨e, he, hid, hu⟩ :=
      counterControl_deletedEndpoint (initialMaxDegree n G) η t s
        (decodeDeleteResponse (S (counterStrategyInput s))) u b id h
    change removeIncident (s.live.filter fun e => e.id ≠ id) u.val = removeIncident s.live u.val
    unfold removeIncident
    rw [List.filter_filter]
    apply List.filter_congr
    intro f hf
    by_cases hfid : f.id = id
    · have hfe : f = e :=
        List.inj_on_of_nodup_map hG.1 (hs.subset hf) (hs.subset he) (hfid.trans hid.symm)
      simp [hfid, hfe, hu]
    · simp [hfid]

theorem counterRunControl_sample_mem {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (ω : ℕ → ℝ) (i : ℕ) (e : Edge) (es : Graph)
    (h : counterRunControl (n := n) G η t S i ω = .sample e es) : e ∈ G := by
  let s := refreshRun n G η t false S ω i
  have hp := counterControl_pending (initialMaxDegree n G) η t s
    (decodeDeleteResponse (S (counterStrategyInput s)))
  change (match counterRunControl (n := n) G η t S i ω with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True) at hp
  rw [h] at hp
  have hmem : e ∈ s.transient ++ s.pending := by simp [hp]
  have hLive : e ∈ s.live := (refreshRun_partition_perm G η t S ω i).mem_iff.mp hmem
  exact (refreshRun_live_deletion_bounds n G η t S ω i).1.subset hLive

end AdaptiveRefresh.Main

open scoped BigOperators
open MeasureTheory

namespace AdaptiveRefresh.Main

/-- A finite choice known from the past can be made inside a conditional
expectation. This applies to the current live edge set, contracted vertex,
and stop flag in the counter process. -/
theorem conditionalExpectation_finite_choice {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (pick : Ω → ι) (hPick : Measurable[m] pick)
    (f : ι → Ω → ℝ) (hInt : ∀ j, Integrable (f j) μ) (mean : ι → ℝ)
    (hMean : ∀ j, μ[f j | m] =ᵐ[μ] fun _ => mean j) :
    μ[fun ω => f (pick ω) ω | m] =ᵐ[μ] fun ω => mean (pick ω) := by
  classical
  let chosen (j : ι) : Set Ω := pick ⁻¹' {j}
  let g (j : ι) : Ω → ℝ := (chosen j).indicator (f j)
  have hs (j : ι) : MeasurableSet[m] (chosen j) := hPick (measurableSet_singleton j)
  have hG (j : ι) : Integrable (g j) μ := (hInt j).indicator (hm _ (hs j))
  have hSum : (fun ω => f (pick ω) ω) = ∑ j ∈ (Finset.univ : Finset ι), g j := by
    funext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (pick ω)]
    · simp [g, chosen]
    · intro j _ hne
      simp [g, chosen, Ne.symm hne]
    · simp
  rw [hSum]
  refine (condExp_finsetSum (fun j _ => hG j) m).trans ?_
  have hEach (j : ι) : μ[g j | m] =ᵐ[μ] (chosen j).indicator (fun _ => mean j) := by
    refine (condExp_indicator (hInt j) (hs j)).trans ?_
    filter_upwards [hMean j] with ω hω
    by_cases h : ω ∈ chosen j <;> simp [h, hω]
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single (pick ω)]
  · simpa [chosen] using hω (pick ω)
  · intro j _ hne
    rw [hω j]
    simp [chosen, Ne.symm hne]
  · simp

end AdaptiveRefresh.Main

open Filter MeasureTheory

namespace AdaptiveRefresh.Main

private noncomputable def adjacencyUniform : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

private instance : IsProbabilityMeasure adjacencyUniform where
  measure_univ := by
    rw [adjacencyUniform, Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

noncomputable def adjacencyCoin (p x : ℝ) : ℝ :=
  (if x < p then p⁻¹ else 0) - 1

theorem adjacencyCoin_measurable (p : ℝ) : Measurable (adjacencyCoin p) := by
  exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).sub_const 1

theorem adjacencyCoin_abs_bound (p x : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    |adjacencyCoin p x| ≤ p⁻¹ := by
  have hInv : 1 ≤ p⁻¹ := by
    simpa using inv_anti₀ hp hp1
  unfold adjacencyCoin
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem adjacencyUniform_Iio (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    adjacencyUniform.real (Set.Iio p) = p := by
  change (adjacencyUniform (Set.Iio p)).toReal = p
  rw [adjacencyUniform, Measure.restrict_apply measurableSet_Iio]
  have he : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le hp1⟩⟩
  rw [he, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp]

private theorem adjacencyUniform_two_point (p a b : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ x, (if x < p then a else b) ∂adjacencyUniform) = p * a + (1 - p) * b := by
  let s := Set.Iio p
  change (∫ x, s.piecewise (fun _ => a) (fun _ => b) x ∂adjacencyUniform) = _
  have hs : MeasurableSet s := measurableSet_Iio
  have h := adjacencyUniform_Iio p hp hp1
  have hc : adjacencyUniform.real sᶜ = 1 - p := by
    rw [measureReal_compl hs, h]
    simp
  rw [integral_piecewise hs (integrable_const a).integrableOn (integrable_const b).integrableOn,
    setIntegral_const, setIntegral_const, show adjacencyUniform.real s = p from h, hc,
    smul_eq_mul, smul_eq_mul]

theorem adjacencyCoin_moments (i : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    (continuousTapeLaw[fun ω => adjacencyCoin p (ω i) | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0) ∧
    (continuousTapeLaw[fun ω => adjacencyCoin p (ω i) ^ 2 | tapePast i] =ᵐ[continuousTapeLaw]
      fun _ => p⁻¹ - 1) := by
  have hm := adjacencyCoin_measurable p
  have hfirst : (∫ x, adjacencyCoin p x ∂adjacencyUniform) = 0 := by
    have h : (fun x => adjacencyCoin p x) = fun x => if x < p then p⁻¹ - 1 else -1 := by
      funext x
      by_cases hx : x < p <;> simp [adjacencyCoin, hx]
    rw [h, adjacencyUniform_two_point p _ _ hp.le hp1]
    field_simp
    ring
  have hsecond : (∫ x, adjacencyCoin p x ^ 2 ∂adjacencyUniform) = p⁻¹ - 1 := by
    have h : (fun x => adjacencyCoin p x ^ 2) = fun x => if x < p then (p⁻¹ - 1) ^ 2 else 1 := by
      funext x
      by_cases hx : x < p <;> simp [adjacencyCoin, hx]
    rw [h, adjacencyUniform_two_point p _ _ hp.le hp1]
    field_simp
    ring
  constructor
  · have h := continuousTapeLaw_condExp_fresh i (adjacencyCoin p) hm
    change continuousTapeLaw[fun ω => adjacencyCoin p (ω i) | tapePast i] =ᵐ[continuousTapeLaw]
      (fun _ => ∫ x, adjacencyCoin p x ∂adjacencyUniform) at h
    rwa [hfirst] at h
  · have h := continuousTapeLaw_condExp_fresh i (fun x => adjacencyCoin p x ^ 2) (hm.pow_const 2)
    change continuousTapeLaw[fun ω => adjacencyCoin p (ω i) ^ 2 | tapePast i] =ᵐ[continuousTapeLaw]
      (fun _ => ∫ x, adjacencyCoin p x ^ 2 ∂adjacencyUniform) at h
    rwa [hsecond] at h

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

noncomputable def adjacencyControlP {n : ℕ} : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .refresh u _ _ => resetProjection u
  | _ => 1

noncomputable def adjacencyControlW {n : ℕ} (p : ℝ) : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .sample e _ => p⁻¹ • adjacencyEdgeDiagonal n e
  | _ => 0

noncomputable def adjacencyControlZ {n : ℕ} (p x : ℝ) : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .sample e _ => adjacencyCoin p x • adjacencyEdge n e
  | _ => 0

noncomputable def adjacencyStateVariance {n : ℕ} (s : RefreshState n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal s.variance

private theorem adjacencyState_sample {n : ℕ} (s : RefreshState n) (e : Edge) (es : Graph)
    (p x : ℝ) (hw : e.weight = 1) :
    adjacencyError (applyCounterControl p x s (.sample e es)) =
      adjacencyError s + adjacencyCoin p x • adjacencyEdge n e := by
  by_cases h : x < p
  · simp only [applyCounterControl, adjacencyError, if_pos h, adjacency_append,
      adjacency_single_edge, adjacencyCoin, hw]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [adjacencyEdge]
    ring
  · simp only [applyCounterControl, adjacencyError, if_neg h, adjacency_append,
      adjacency_single_edge, adjacencyCoin, hw]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem adjacencyVariance_sample {n : ℕ} (s : RefreshState n) (e : Edge) (es : Graph)
    (p x : ℝ) :
    adjacencyStateVariance (applyCounterControl p x s (.sample e es)) =
      adjacencyStateVariance s + p⁻¹ • adjacencyEdgeDiagonal n e := by
  simp only [adjacencyStateVariance, adjacencyEdgeDiagonal, applyCounterControl]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  funext v
  by_cases h : v.val = e.u ∨ v.val = e.v <;> simp [h]

private theorem adjacencyContract_variance {n : ℕ} (s : RefreshState n) (u : Fin n)
    (flag : Bool) (x : ℝ) :
    adjacencyStateVariance (contract u flag false x s) =
      resetProjection u * adjacencyStateVariance s * (resetProjection u).transpose := by
  unfold adjacencyStateVariance
  rw [resetProjection_diagonal]
  congr 1
  funext v
  simp [contract, Function.update_apply]

theorem adjacencyStep_recurrences {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let p := samplingRate η (initialMaxDegree n G) G.length
    let s := refreshRun n G η t false S ω i
    let s' := refreshRun n G η t false S ω (i + 1)
    let a := counterRunControl (n := n) G η t S i ω
    let P := adjacencyControlP a
    adjacencyError s' = P * adjacencyError s * P.transpose + adjacencyControlZ p (ω i) a ∧
    adjacencyStateVariance s' =
      P * adjacencyStateVariance s * P.transpose + adjacencyControlW p a := by
  dsimp only
  let p := samplingRate η (initialMaxDegree n G) G.length
  let s := refreshRun n G η t false S ω i
  let a := counterRunControl (n := n) G η t S i ω
  have he : refreshRun n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
    refreshStep_applyCounterControl n G η t S ω i s
  change adjacencyError (refreshRun n G η t false S ω (i + 1)) =
      adjacencyControlP a * adjacencyError s * (adjacencyControlP a).transpose +
        adjacencyControlZ p (ω i) a ∧
    adjacencyStateVariance (refreshRun n G η t false S ω (i + 1)) =
      adjacencyControlP a * adjacencyStateVariance s * (adjacencyControlP a).transpose +
        adjacencyControlW p a
  rw [he]
  clear he
  cases ha : a with
  | idle | stop =>
    simp [adjacencyControlP, adjacencyControlZ, adjacencyControlW, applyCounterControl,
      adjacencyError, adjacencyStateVariance]
  | sample e es =>
    have hm : e ∈ G := counterRunControl_sample_mem G η t S ω i e es ha
    simpa [adjacencyControlP, adjacencyControlZ, adjacencyControlW] using
      And.intro (adjacencyState_sample s e es p (ω i) (hctx.2.1 e hm))
        (adjacencyVariance_sample s e es p (ω i))
  | refresh u flag id =>
    let q := counterRepairInput s id
    have hApplied : applyCounterControl p (ω i) s (.refresh u flag id) =
        contract u flag false (ω i) q := by
      cases id <;> rfl
    have hAdjH : q.H = s.H := by cases id <;> rfl
    have hVar : adjacencyStateVariance q = adjacencyStateVariance s := by cases id <;> rfl
    have hL := removeIncident_counterDeletion_eq G η t hctx.1 S ω i u flag id ha
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [ha] at hp
    have hperm := refreshRun_partition_perm (n := n) G η t S ω i
    change (s.transient ++ s.pending).Perm s.live at hperm
    have hap : adjacency n s.transient = adjacency n s.live := by
      rw [show s.pending = [] from hp, List.append_nil] at hperm
      exact adjacency_perm n hperm
    simp only [hApplied, adjacencyControlP, adjacencyControlZ, adjacencyControlW, add_zero]
    refine ⟨?_, (adjacencyContract_variance q u flag (ω i)).trans (by rw [hVar])⟩
    change adjacency n (removeIncident q.H u.val) - adjacency n (removeIncident q.live u.val) =
      resetProjection u * adjacencyError s * (resetProjection u).transpose
    change removeIncident q.live u.val = removeIncident s.live u.val at hL
    rw [hAdjH, hL, adjacency_resetProjection, adjacency_resetProjection, ← hap]
    unfold adjacencyError
    rw [Matrix.mul_sub, Matrix.sub_mul]

noncomputable def adjacencyMatrixInput {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (A : CounterControl n → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → (ℕ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω => A (counterRunControl G η t S i ω)

noncomputable def adjacencyInnovation {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) :
    ℕ → (ℕ → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω =>
    adjacencyControlZ (samplingRate η (initialMaxDegree n G) G.length) (ω i)
      (counterRunControl G η t S i ω)

theorem adjacencyProcess_recursions {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let P := adjacencyMatrixInput (n := n) G η t S adjacencyControlP
    let W := adjacencyMatrixInput G η t S
      (adjacencyControlW (samplingRate η (initialMaxDegree n G) G.length))
    let Z := adjacencyInnovation (n := n) G η t S
    let s := refreshRun n G η t false S ω i
    matrixProcess P Z i ω = adjacencyError s ∧ matrixProcess P W i ω = adjacencyStateVariance s := by
  induction i with
  | zero =>
    simp [matrixProcess, refreshRun, adjacencyStateVariance, adjacencyError, adjacency_nil]
  | succ i ih =>
    dsimp only at ih ⊢
    simp only [matrixProcess, adjacencyMatrixInput, adjacencyInnovation, ih.1, ih.2]
    exact ⟨(adjacencyStep_recurrences G η t hctx S ω i).1.symm,
      (adjacencyStep_recurrences G η t hctx S ω i).2.symm⟩

end AdaptiveRefresh.Main

open Filter MeasureTheory

namespace AdaptiveRefresh.Main

def adjacencyEdgeOfControl {n : ℕ} : CounterControl n → Matrix (Fin n) (Fin n) ℝ
  | .sample e _ => adjacencyEdge n e
  | _ => 0

def adjacencyDiagonalOfControl {n : ℕ} (a : CounterControl n) (v : Fin n) : ℝ :=
  match a with
  | .sample e _ => if v.val = e.u ∨ v.val = e.v then 1 else 0
  | _ => 0

theorem adjacencyControlZ_as_smul {n : ℕ} (p x : ℝ) (a : CounterControl n) :
    adjacencyControlZ p x a = adjacencyCoin p x • adjacencyEdgeOfControl a := by
  cases a <;> simp [adjacencyControlZ, adjacencyEdgeOfControl]

theorem adjacencyControlW_as_diagonal {n : ℕ} (p : ℝ) (a : CounterControl n) :
    adjacencyControlW p a = Matrix.diagonal (fun v => p⁻¹ * adjacencyDiagonalOfControl a v) := by
  cases a <;> simp [adjacencyControlW, adjacencyDiagonalOfControl, adjacencyEdgeDiagonal,
    ← Matrix.diagonal_smul, Pi.smul_apply, smul_eq_mul]

theorem adjacencyControl_square {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (p : ℝ) (ω : ℕ → ℝ) (i : ℕ) :
    let a := counterRunControl (n := n) G η t S i ω
    adjacencyControlZ p (ω i) a * adjacencyControlZ p (ω i) a =
      Matrix.diagonal (fun v => adjacencyCoin p (ω i) ^ 2 * adjacencyDiagonalOfControl a v) := by
  dsimp only
  cases ha : counterRunControl (n := n) G η t S i ω with
  | idle | stop | refresh => simp [adjacencyControlZ, adjacencyDiagonalOfControl]
  | sample e es =>
    have he := hG.2 e (counterRunControl_sample_mem G η t S ω i e es ha)
    rw [adjacencyControlZ, smul_mul_assoc, mul_smul_comm,
      adjacencyEdge_square e he.1 he.2.1 he.2.2.1, smul_smul, ← pow_two]
    simp only [adjacencyDiagonalOfControl, adjacencyEdgeDiagonal, ← Matrix.diagonal_smul,
      Pi.smul_apply, smul_eq_mul]
    rfl

private theorem condExp_predictable_mul_const {i : ℕ} {f g : (ℕ → ℝ) → ℝ}
    (hf : Measurable[tapePast i] f) (hg : Measurable g)
    (hfNorm : ∀ ω, |f ω| ≤ 1) (B C : ℝ) (hB : 0 ≤ B) (hBnd : ∀ ω, |g ω| ≤ B)
    (hmean : continuousTapeLaw[g | tapePast i] =ᵐ[continuousTapeLaw] fun _ => C) :
    continuousTapeLaw[f * g | tapePast i] =ᵐ[continuousTapeLaw] fun ω => f ω * C := by
  have hfg : Measurable (f * g) := (hf.mono (tapePast.le i) le_rfl).mul hg
  have hgI : Integrable g continuousTapeLaw :=
    Integrable.of_bound hg.aestronglyMeasurable B
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hBnd ω)
  have hfgI : Integrable (f * g) continuousTapeLaw := by
    refine Integrable.of_bound hfg.aestronglyMeasurable B (Eventually.of_forall fun ω => ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hfNorm ω) (hBnd ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hfgI hgI).trans ?_
  filter_upwards [hmean] with ω hω
  change f ω * continuousTapeLaw[g | tapePast i] ω = f ω * C
  rw [hω]

theorem adjacency_conditional_firstMoment {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw, conditionalMatrix continuousTapeLaw (tapePast i) Z ω = 0 := by
  dsimp only
  have he (u v : Fin n) :
      continuousTapeLaw[fun ω => adjacencyControlZ p (ω i)
        (counterRunControl G η t S i ω) u v | tapePast i] =ᵐ[continuousTapeLaw] fun _ => 0 := by
    let f (ω : ℕ → ℝ) := adjacencyEdgeOfControl (counterRunControl G η t S i ω) u v
    let g (ω : ℕ → ℝ) := adjacencyCoin p (ω i)
    have hf : Measurable[tapePast i] f :=
      counterControl_observation_measurable G η t S hS i (fun _ a => adjacencyEdgeOfControl a u v)
        (fun _ _ _ => rfl)
    have hfg : (fun ω => adjacencyControlZ p (ω i) (counterRunControl G η t S i ω) u v) = f * g := by
      funext ω
      simp [adjacencyControlZ_as_smul, f, g, mul_comm]
    have hfn (ω : ℕ → ℝ) : |f ω| ≤ 1 := by
      unfold f
      cases counterRunControl (n := n) G η t S i ω <;> simp [adjacencyEdgeOfControl, adjacencyEdge]
      split <;> norm_num
    rw [hfg]
    have h := condExp_predictable_mul_const hf ((adjacencyCoin_measurable p).comp (measurable_pi_apply i))
      hfn p⁻¹ 0 (by positivity) (fun ω => adjacencyCoin_abs_bound p (ω i) hp hp1)
      (adjacencyCoin_moments i p hp hp1).1
    change continuousTapeLaw[f * g | tapePast i] =ᵐ[continuousTapeLaw]
      (fun ω => f ω * 0) at h
    simpa only [mul_zero] using h
  have h : ∀ᵐ ω ∂continuousTapeLaw, ∀ u v : Fin n,
      continuousTapeLaw[fun ξ => adjacencyControlZ p (ξ i)
        (counterRunControl G η t S i ξ) u v | tapePast i] ω = 0 :=
    ae_all_iff.mpr (fun u => ae_all_iff.mpr (he u))
  filter_upwards [h] with ω hω
  ext u v
  exact hω u v

theorem adjacency_conditional_secondMoment {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (hS : Measurable S)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw,
      conditionalMatrix continuousTapeLaw (tapePast i) (fun ξ => Z ξ * Z ξ) ω =
        Matrix.diagonal (fun v =>
          (p⁻¹ - 1) * adjacencyDiagonalOfControl (counterRunControl G η t S i ω) v) := by
  dsimp only
  let q (ω : ℕ → ℝ) := counterRunControl (n := n) G η t S i ω
  let g (ω : ℕ → ℝ) := adjacencyCoin p (ω i) ^ 2
  have he (v : Fin n) :
      continuousTapeLaw[(fun ω => adjacencyDiagonalOfControl (q ω) v) * g | tapePast i]
        =ᵐ[continuousTapeLaw]
        fun ω => adjacencyDiagonalOfControl (q ω) v * (p⁻¹ - 1) := by
    apply condExp_predictable_mul_const _
      (((adjacencyCoin_measurable p).pow_const 2).comp (measurable_pi_apply i))
      _ (p⁻¹ ^ 2) _ (sq_nonneg _) _ (adjacencyCoin_moments i p hp hp1).2
    · exact counterControl_observation_measurable G η t S hS i
        (fun _ a => adjacencyDiagonalOfControl a v) (fun _ _ _ => rfl)
    · intro ω
      unfold q
      cases counterRunControl (n := n) G η t S i ω <;> simp [adjacencyDiagonalOfControl]
      split <;> norm_num
    · intro ω
      change |adjacencyCoin p (ω i) ^ 2| ≤ p⁻¹ ^ 2
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (adjacencyCoin_abs_bound p (ω i) hp hp1) 2
  have hv : ∀ᵐ ω ∂continuousTapeLaw, ∀ v : Fin n,
      continuousTapeLaw[(fun ξ => adjacencyDiagonalOfControl (q ξ) v) * g | tapePast i] ω =
        adjacencyDiagonalOfControl (q ω) v * (p⁻¹ - 1) :=
    ae_all_iff.mpr he
  have hsquare : (fun ω =>
      adjacencyControlZ p (ω i) (q ω) * adjacencyControlZ p (ω i) (q ω)) =
      (fun ω => Matrix.diagonal (fun v => g ω * adjacencyDiagonalOfControl (q ω) v)) := by
    funext ω
    exact adjacencyControl_square G η t S hG p ω i
  change ∀ᵐ ω ∂continuousTapeLaw,
    conditionalMatrix continuousTapeLaw (tapePast i)
      (fun ξ => adjacencyControlZ p (ξ i) (q ξ) * adjacencyControlZ p (ξ i) (q ξ)) ω =
      Matrix.diagonal (fun v => (p⁻¹ - 1) * adjacencyDiagonalOfControl (q ω) v)
  rw [hsquare]
  filter_upwards [hv] with ω hω
  ext u v
  by_cases huv : u = v
  · subst v
    have hmul : (fun ξ => g ξ * adjacencyDiagonalOfControl (q ξ) u) =
        (fun ξ => adjacencyDiagonalOfControl (q ξ) u) * g := by
      funext ξ
      exact mul_comm _ _
    simpa [conditionalMatrix, hmul, mul_comm (adjacencyDiagonalOfControl (q ω) u)] using hω u
  · simp [conditionalMatrix, Matrix.diagonal_apply_ne _ huv, condExp_const (tapePast.le i)]

theorem adjacency_conditional_variance_bound {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (hS : Measurable S)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    let Z ω := adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)
    ∀ᵐ ω ∂continuousTapeLaw,
      Loewner (conditionalMatrix continuousTapeLaw (tapePast i) (fun ξ => Z ξ * Z ξ) ω)
        (adjacencyControlW p (counterRunControl G η t S i ω)) := by
  dsimp only
  filter_upwards [adjacency_conditional_secondMoment G η t S hG hS p hp hp1 i] with ω hω
  rw [hω, adjacencyControlW_as_diagonal]
  intro x
  apply Finset.sum_le_sum
  intro u _
  simp [Matrix.diagonal_apply, mul_ite, ite_mul]
  have hpv : 0 ≤ adjacencyDiagonalOfControl (counterRunControl (n := n) G η t S i ω) u := by
    cases counterRunControl (n := n) G η t S i ω <;> simp [adjacencyDiagonalOfControl]
    split <;> norm_num
  calc
    _ = ((p⁻¹ - 1) * adjacencyDiagonalOfControl (counterRunControl G η t S i ω) u) * x u ^ 2 := by ring
    _ ≤ (p⁻¹ * adjacencyDiagonalOfControl (counterRunControl G η t S i ω) u) * x u ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpv) (sq_nonneg _)
    _ = _ := by ring

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem measure_compl_le_of_probability_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω)
    (hm : MeasurableSet good) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hgood : ENNReal.ofReal (1 - d) ≤ μ good) :
    μ goodᶜ ≤ ENNReal.ofReal d := by
  have hreal : 1 - d ≤ μ.real good := by
    rw [← ENNReal.toReal_ofReal (sub_nonneg.mpr hd1)]
    exact ENNReal.toReal_mono (measure_ne_top μ good) hgood
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ goodᶜ) hd).mpr
  change μ.real goodᶜ ≤ d
  rw [measureReal_compl hm]
  simp
  linarith

theorem measure_lower_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω)
    (d : ℝ) (hd : 0 ≤ d) (hbad : μ goodᶜ ≤ ENNReal.ofReal d) :
    ENNReal.ofReal (1 - d) ≤ μ good := by
  rw [ENNReal.ofReal_sub _ hd, ENNReal.ofReal_one]
  apply tsub_le_iff_right.mpr
  have hu := measure_union_le (μ := μ) good goodᶜ
  rw [Set.union_compl_self, measure_univ] at hu
  exact hu.trans (add_le_add le_rfl hbad)

theorem measure_lower_of_three_failure_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good bad₁ bad₂ bad₃ : Set Ω)
    (d₁ d₂ d₃ : ℝ) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (h₃ : 0 ≤ d₃)
    (hcover : goodᶜ ⊆ (bad₁ ∪ bad₂) ∪ bad₃)
    (hb₁ : μ bad₁ ≤ ENNReal.ofReal d₁)
    (hb₂ : μ bad₂ ≤ ENNReal.ofReal d₂)
    (hb₃ : μ bad₃ ≤ ENNReal.ofReal d₃) :
    ENNReal.ofReal (1 - (d₁ + d₂ + d₃)) ≤ μ good := by
  apply measure_lower_of_compl_le μ good _ (by positivity)
  calc
    _ ≤ μ ((bad₁ ∪ bad₂) ∪ bad₃) := measure_mono hcover
    _ ≤ μ (bad₁ ∪ bad₂) + μ bad₃ := measure_union_le _ _
    _ ≤ (μ bad₁ + μ bad₂) + μ bad₃ := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (ENNReal.ofReal d₁ + ENNReal.ofReal d₂) + ENNReal.ofReal d₃ :=
      add_le_add (add_le_add hb₁ hb₂) hb₃
    _ = _ := by rw [← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃]

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

noncomputable def adjacencyErrorBound (n : ℕ) (G : Graph) (η : ℝ) : ℝ :=
  η * initialMaxDegree n G / 2

noncomputable def adjacencyVarianceBound (n : ℕ) (G : Graph) (η : ℝ) : ℝ :=
  44 * initialMaxDegree n G * Real.log G.length /
    samplingRate η (initialMaxDegree n G) G.length

def refreshStepHorizon (G : Graph) : ℕ := 8 * G.length ^ 2

def refreshCountGood (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) : Set (ℕ → ℝ) :=
  {ω | ∀ i, (refreshRun n G η (min t G.length) false S ω i).refreshes < 2 * min t G.length + 3}

def trueCounterGood (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) : Set (ℕ → ℝ) :=
  {ω | ∀ i, BeforeRefreshHorizon G.length (refreshRun n G η t false S ω i) →
    (∀ v, (refreshRun n G η t false S ω i).trueCounter v <
      9 * initialMaxDegree n G + 42 * initialMaxDegree n G * Real.log G.length) ∧
    9 * initialMaxDegree n G + 42 * initialMaxDegree n G * Real.log G.length <
      43 * initialMaxDegree n G * Real.log G.length}

def adjacencyTailBad (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) : Set (ℕ → ℝ) :=
  {ω | ∃ i ≤ refreshStepHorizon G,
    adjacencyErrorBound n G η ≤ opNorm (adjacencyError (refreshRun n G η t false S ω i)) ∧
      opNorm (Matrix.diagonal (refreshRun n G η t false S ω i).variance) ≤
        adjacencyVarianceBound n G η}

def adjacencyAndTerminationGood (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) :
    Set (ℕ → ℝ) :=
  {ω | (refreshRun n G η t false S ω (refreshStepHorizon G)).stopped = true ∧
    ∀ i, opNorm (adjacencyError (refreshRun n G η t false S ω i)) ≤ adjacencyErrorBound n G η}

theorem refreshFailureBudget_le (m : ℕ) (hm : 3 ≤ m) :
    (m : ℝ)⁻¹ ^ 10 + (m : ℝ)⁻¹ ^ 10 + (m : ℝ)⁻¹ ^ 10 ≤ (m : ℝ)⁻¹ ^ 9 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  have hi : 3 * (m : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hm'
  rw [show (10 : ℕ) = 9 + 1 by decide, pow_succ]
  calc
    _ = (m : ℝ)⁻¹ ^ 9 * (3 * (m : ℝ)⁻¹) := by ring
    _ ≤ (m : ℝ)⁻¹ ^ 9 * 1 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := mul_one _

theorem adjacency_joint_reduction (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (hm : 3 ≤ G.length)
    (hrefreshMeas : MeasurableSet (refreshCountGood n G η t S))
    (hcounterMeas : MeasurableSet (trueCounterGood n G η t S))
    (hrefresh : ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 10) ≤
      continuousTapeLaw (refreshCountGood n G η t S))
    (hcounter : ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 10) ≤
      continuousTapeLaw (trueCounterGood n G η t S))
    (htail : continuousTapeLaw (adjacencyTailBad n G η t S) ≤
      ENNReal.ofReal ((G.length : ℝ)⁻¹ ^ 10))
    (hvarianceHorizon : ∀ ω, ω ∈ refreshCountGood n G η t S →
      ω ∈ trueCounterGood n G η t S →
      (refreshRun n G η t false S ω (refreshStepHorizon G)).stopped = true ∧
      ∀ i ≤ refreshStepHorizon G,
        opNorm (Matrix.diagonal (refreshRun n G η t false S ω i).variance) ≤
          adjacencyVarianceBound n G η)
    (habsorb : ∀ ω i j, i ≤ j → (refreshRun n G η t false S ω i).stopped = true →
      refreshRun n G η t false S ω j = refreshRun n G η t false S ω i) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤
      continuousTapeLaw (adjacencyAndTerminationGood n G η t S) := by
  let d := (G.length : ℝ)⁻¹ ^ 10
  have hd : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    have hm' : (1 : ℝ) ≤ G.length := by exact_mod_cast (by omega : 1 ≤ G.length)
    have hi : (G.length : ℝ)⁻¹ ≤ 1 := by simpa using inv_anti₀ (by linarith : (0 : ℝ) < 1) hm'
    exact pow_le_one₀ (by positivity) hi
  refine (ENNReal.ofReal_le_ofReal (sub_le_sub_left (refreshFailureBudget_le G.length hm) 1)).trans ?_
  apply measure_lower_of_three_failure_bounds continuousTapeLaw _
    (refreshCountGood n G η t S)ᶜ (trueCounterGood n G η t S)ᶜ
    (adjacencyTailBad n G η t S) d d d hd hd hd
  · intro ω hω
    by_contra hb
    have h₁ : ω ∈ refreshCountGood n G η t S := by
      by_contra hh
      exact hb (Or.inl (Or.inl hh))
    have h₂ : ω ∈ trueCounterGood n G η t S := by
      by_contra hh
      exact hb (Or.inl (Or.inr hh))
    have h₃ : ω ∉ adjacencyTailBad n G η t S := fun hh => hb (Or.inr hh)
    obtain ⟨hs, hv⟩ := hvarianceHorizon ω h₁ h₂
    apply hω
    refine ⟨hs, fun i => ?_⟩
    have hfin (j : ℕ) (hj : j ≤ refreshStepHorizon G) :
        opNorm (adjacencyError (refreshRun n G η t false S ω j)) ≤ adjacencyErrorBound n G η := by
      by_contra! h
      exact h₃ ⟨j, hj, h.le, hv j hj⟩
    by_cases hi : i ≤ refreshStepHorizon G
    · exact hfin i hi
    · rw [habsorb ω _ i (Nat.le_of_not_ge hi) hs]
      exact hfin _ le_rfl
  · exact measure_compl_le_of_probability_lower continuousTapeLaw _ hrefreshMeas d hd hd1 hrefresh
  · exact measure_compl_le_of_probability_lower continuousTapeLaw _ hcounterMeas d hd hd1 hcounter
  · exact htail

theorem adjacency_error_reduction (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (hjoint : ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤
      continuousTapeLaw (adjacencyAndTerminationGood n G η t S)) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω | ∀ i,
      opNorm (adjacencyError (refreshRun n G η t false S ω i)) ≤ η * initialMaxDegree n G / 2} :=
  hjoint.trans (measure_mono fun _ hω => hω.2)

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem refresh_state_events_measurable {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (P : ℕ → RefreshState n → Prop)
    (hP : ∀ i (q : CounterShell n) ω, P i (q.render ω) ↔ P i q.state) :
    MeasurableSet {ω | ∀ i, P i (refreshRun n G η t false S ω i)} := by
  classical
  let E (i : ℕ) : Set (ℕ → ℝ) :=
    {ω | P i (refreshRun n G η t false S ω i)}
  have heq : {ω | ∀ i, P i (refreshRun n G η t false S ω i)} = ⋂ i, E i := by
    ext ω
    simp [E]
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  have h : Measurable[tapePast i] (fun ω => decide (P i (refreshRun n G η t false S ω i))) :=
    counterControl_observation_measurable G η t S hS i
      (fun s _ => decide (P i s))
      (fun q ω _ => by rw [hP i q ω])
  have hb : Measurable (fun ω => decide (P i (refreshRun n G η t false S ω i))) :=
    h.mono (tapePast.le i) le_rfl
  have hset : E i = (fun ω => decide (P i (refreshRun n G η t false S ω i))) ⁻¹' {true} := by
    ext ω
    simp [E]
  rw [hset]
  exact hb (measurableSet_singleton true)

theorem refreshCountGood_measurable (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) :
    MeasurableSet (refreshCountGood n G η t S) :=
  refresh_state_events_measurable G η (min t G.length) S hS
    (fun _ s => s.refreshes < 2 * min t G.length + 3) (fun _ _ _ => Iff.rfl)

theorem trueCounterGood_measurable (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) :
    MeasurableSet (trueCounterGood n G η t S) :=
  refresh_state_events_measurable G η t S hS
    (fun _ s => BeforeRefreshHorizon G.length s →
      (∀ v, s.trueCounter v < 9 * initialMaxDegree n G +
        42 * initialMaxDegree n G * Real.log G.length) ∧
      9 * initialMaxDegree n G + 42 * initialMaxDegree n G * Real.log G.length <
        43 * initialMaxDegree n G * Real.log G.length)
    (fun _ _ _ => Iff.rfl)

theorem refresh_stopped_absorbs (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j)
    (h : (refreshRun n G η t false S ω i).stopped = true) :
    refreshRun n G η t false S ω j = refreshRun n G η t false S ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, refreshRun, ih]
    simp [refreshStep, h]

theorem adjacency_joint_from_existing_bounds (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S)
    (hm : 3 ≤ G.length)
    (hcounter : ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 10) ≤
      continuousTapeLaw (trueCounterGood n G η t S))
    (htail : continuousTapeLaw (adjacencyTailBad n G η t S) ≤
      ENNReal.ofReal ((G.length : ℝ)⁻¹ ^ 10))
    (hvarianceHorizon : ∀ ω, ω ∈ refreshCountGood n G η t S →
      ω ∈ trueCounterGood n G η t S →
      (refreshRun n G η t false S ω (refreshStepHorizon G)).stopped = true ∧
      ∀ i ≤ refreshStepHorizon G,
        opNorm (Matrix.diagonal (refreshRun n G η t false S ω i).variance) ≤
          adjacencyVarianceBound n G η) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤
      continuousTapeLaw (adjacencyAndTerminationGood n G η t S) := by
  exact adjacency_joint_reduction n G η t S hm (refreshCountGood_measurable n G η t S hS)
    (trueCounterGood_measurable n G η t S hS)
    (refresh_count_continuous n G η (min t G.length) hctx S hS) hcounter htail
    hvarianceHorizon (refresh_stopped_absorbs n G η t S)

end AdaptiveRefresh.Main

open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace AdaptiveRefresh.Main

private theorem adjacencyProjection_contractive {n : ℕ} (a : CounterControl n) :
    Loewner (adjacencyControlP a * (adjacencyControlP a).transpose) 1 := by
  cases a with
  | idle | stop | sample => intro x; simp [adjacencyControlP]
  | refresh u f id =>
    have h := resetProjection_diagonal u (fun _ => 1)
    rw [Matrix.diagonal_one, mul_one] at h
    change Loewner (resetProjection u * (resetProjection u).transpose) 1
    rw [h, ← Matrix.diagonal_one]
    intro x
    apply Finset.sum_le_sum
    intro v _
    simp [Matrix.diagonal_apply, mul_ite, ite_mul]
    by_cases hv : v = u
    · simp [hv, mul_self_nonneg]
    · simp [hv]

private theorem adjacencyInnovation_norm {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hG : ValidGraph n G) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (i : ℕ) (ω : ℕ → ℝ) :
    opNorm (adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)) ≤ p⁻¹ := by
  cases h : counterRunControl (n := n) G η t S i ω with
  | idle | stop | refresh =>
    change ‖(0 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ p⁻¹
    simp [inv_nonneg.mpr hp.le]
  | sample e es =>
    have he := hG.2 e (counterRunControl_sample_mem G η t S ω i e es h)
    change ‖adjacencyCoin p (ω i) • adjacencyEdge n e‖ ≤ p⁻¹
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |adjacencyCoin p (ω i)| * 1 :=
        mul_le_mul_of_nonneg_left (adjacencyEdge_opNorm_le_one e he.1 he.2.1 he.2.2.1)
          (abs_nonneg _)
      _ ≤ p⁻¹ := by simpa using adjacencyCoin_abs_bound p (ω i) hp hp1

private theorem adjacencyInnovation_measurable {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (hS : Measurable S) (p : ℝ) (i : ℕ) (u v : Fin n) :
    Measurable[tapePast (i + 1)] (fun ω =>
      adjacencyControlZ p (ω i) (counterRunControl G η t S i ω) u v) := by
  let f (ω : ℕ → ℝ) := adjacencyEdgeOfControl (counterRunControl G η t S i ω) u v
  have hPred : Measurable[tapePast i] f :=
    counterControl_observation_measurable G η t S hS i (fun _ a => adjacencyEdgeOfControl a u v)
      (fun _ _ _ => rfl)
  letI : MeasurableSpace (ℕ → ℝ) := tapePast (i + 1)
  have hf : Measurable f := hPred.mono (tapePast.mono (Nat.le_succ i)) le_rfl
  have hx : Measurable (fun ω : ℕ → ℝ => ω i) :=
    tapePast_measurable_coordinate (Nat.lt_succ_self i)
  have he : (fun ω => adjacencyControlZ p (ω i) (counterRunControl G η t S i ω) u v) =
      (adjacencyCoin p ∘ fun ω : ℕ → ℝ => ω i) * f := by
    funext ω
    simp [adjacencyControlZ_as_smul, f]
  rw [he]
  exact ((adjacencyCoin_measurable p).comp hx).mul hf

theorem adjacency_tail_from_Freedman (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S)
    (hvariance : 0 ≤ adjacencyVarianceBound n G η)
    (hconstants :
      2 * (n : ℝ) * ((refreshStepHorizon G : ℝ) + 1) *
        freedmanFactor (samplingRate η (initialMaxDegree n G) G.length)⁻¹
          (adjacencyVarianceBound n G η) (adjacencyErrorBound n G η) ≤ (G.length : ℝ)⁻¹ ^ 10) :
    continuousTapeLaw (adjacencyTailBad n G η t S) ≤ ENNReal.ofReal ((G.length : ℝ)⁻¹ ^ 10) := by
  let p := samplingRate η (initialMaxDegree n G) G.length
  let N := refreshStepHorizon G
  let V := adjacencyVarianceBound n G η
  let τ := adjacencyErrorBound n G η
  let P := adjacencyMatrixInput (n := n) G η t S adjacencyControlP
  let W := adjacencyMatrixInput (n := n) G η t S (adjacencyControlW p)
  let Z := adjacencyInnovation (n := n) G η t S
  have hp : 0 < p := hctx.2.2.2.2.2.2.2.1
  have hp1 : p ≤ 1 := hctx.2.2.2.2.2.2.2.2.le
  have hd : 0 < n := Nat.lt_of_lt_of_le (by decide) hctx.2.2.1
  have hτ : 0 ≤ τ :=
    div_nonneg (mul_nonneg hctx.2.2.2.2.1.le hctx.2.2.2.2.2.2.1.le) (by norm_num)
  have hprob :
      continuousTapeLaw {ω | ∃ i ≤ N, τ ≤ opNorm (matrixProcess P Z i ω) ∧
        opNorm (matrixProcess P W i ω) ≤ V} ≤
        ENNReal.ofReal (2 * (n : ℝ) * ((N : ℝ) + 1) * freedmanFactor p⁻¹ V τ) := by
    apply contractive_freedman continuousTapeLaw n N hd tapePast P W Z p⁻¹ V τ
      (by positivity) hvariance hτ
    · intro j hj _ u v
      cases j with
      | zero => omega
      | succ i =>
        exact counterControl_observation_measurable G η t S hS i
          (fun _ a => adjacencyControlP a u v) (fun _ _ _ => rfl)
    · intro j hj _ u v
      cases j with
      | zero => omega
      | succ i =>
        exact counterControl_observation_measurable G η t S hS i
          (fun _ a => adjacencyControlW p a u v) (fun _ _ _ => rfl)
    · intro j hj _ u v
      cases j with
      | zero => omega
      | succ i => exact adjacencyInnovation_measurable G η t S hS p i u v
    · intro j hj _
      cases j with
      | zero => omega
      | succ i =>
        exact Eventually.of_forall fun ω => by
          change (adjacencyControlW p (counterRunControl (n := n) G η t S i ω)).IsSymm
          rw [adjacencyControlW_as_diagonal]
          exact Matrix.isSymm_diagonal _
    · intro j hj _
      cases j with
      | zero => omega
      | succ i =>
        exact Eventually.of_forall fun ω => by
          change (adjacencyControlZ p (ω i) (counterRunControl (n := n) G η t S i ω)).IsSymm
          cases counterRunControl (n := n) G η t S i ω with
          | idle | stop | refresh => simp [adjacencyControlZ, Matrix.IsSymm]
          | sample e es =>
            simp only [adjacencyControlZ, Matrix.IsSymm, Matrix.transpose_smul]
            exact congrArg (fun A => adjacencyCoin p (ω i) • A) (adjacencyEdge_symm n e)
    · intro j hj _
      cases j with
      | zero => omega
      | succ i =>
        exact Eventually.of_forall fun ω =>
          adjacencyProjection_contractive (counterRunControl (n := n) G η t S i ω)
    · intro j hj _
      cases j with
      | zero => omega
      | succ i => exact adjacency_conditional_firstMoment G η t S hS p hp hp1 i
    · intro j hj _
      cases j with
      | zero => omega
      | succ i => exact adjacency_conditional_variance_bound G η t S hctx.1 hS p hp hp1 i
    · intro j hj _
      cases j with
      | zero => omega
      | succ i => exact Eventually.of_forall (adjacencyInnovation_norm (n := n) G η t S hctx.1 p hp hp1 i)
  have he : adjacencyTailBad n G η t S = {ω | ∃ i ≤ N,
      τ ≤ opNorm (matrixProcess P Z i ω) ∧ opNorm (matrixProcess P W i ω) ≤ V} := by
    ext ω
    simp only [adjacencyTailBad, Set.mem_setOf_eq, N, τ, V]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    have hrec := adjacencyProcess_recursions G η t hctx S ω i
    change matrixProcess P Z i ω = adjacencyError (refreshRun n G η t false S ω i) ∧
      matrixProcess P W i ω = Matrix.diagonal (refreshRun n G η t false S ω i).variance at hrec
    rw [hrec.1, hrec.2]
  rw [he]
  exact hprob.trans (ENNReal.ofReal_le_ofReal hconstants)

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

theorem pairWeights_sum_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).map Edge.weight).sum := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then e.weight else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv⟩
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then e.weight else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then e.weight else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

theorem degree_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    degree n L u = ((incident L u.val).map Edge.weight).sum := by
  exact pairWeights_sum_eq_incident_weight n L hL u

end AdaptiveRefresh.Main

open scoped BigOperators

namespace AdaptiveRefresh.Main

private theorem incident_weight_of_unweighted (G : Graph) (hw : ∀ e ∈ G, e.weight = 1) :
    (G.map Edge.weight).sum = (G.length : ℝ) := by
  induction G with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hw e (by simp), ih (fun f hf => hw f (by simp [hf])), add_comm]

theorem initialMaxDegree_le_edgeCount (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G ≤ (G.length : ℝ) := by
  have hdeg (u : Fin n) : degree n G u ≤ (G.length : ℝ) := by
    rw [degree_eq_incident_weight n G (fun e he =>
      ⟨(hG.2 e he).1, (hG.2 e he).2.1, (hG.2 e he).2.2.1⟩),
      incident_weight_of_unweighted (incident G u.val) (fun e he => hw e (List.mem_filter.mp he).1)]
    exact_mod_cast List.length_filter_le _ G
  have hfold (l : List ℝ) (a : ℝ) (ha : a ≤ (G.length : ℝ))
      (hl : ∀ x ∈ l, x ≤ (G.length : ℝ)) : l.foldl max a ≤ (G.length : ℝ) := by
    induction l generalizing a with
    | nil => exact ha
    | cons x xs ih =>
      exact ih _ (max_le ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))
  apply hfold _ 0 (Nat.cast_nonneg _)
  intro x hx
  obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
  exact hdeg u

theorem degree_of_live_supported_le_initial (n : ℕ) (G H : Graph) (v : Fin n)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hsub : H.Sublist G) :
    degree n H v ≤ initialMaxDegree n G := by
  have hv (L : Graph) (hL : L.Sublist G) : degree n L v = ((incident L v.val).length : ℝ) := by
    rw [degree_eq_incident_weight n _ (fun e he =>
      let he' := hG.2 e (hL.subset he)
      ⟨he'.1, he'.2.1, he'.2.2.1⟩)]
    exact incident_weight_of_unweighted _ (fun e he => hw e (hL.subset (List.mem_filter.mp he).1))
  have hle : degree n H v ≤ degree n G v := by
    rw [hv H hsub, hv G (List.Sublist.refl G)]
    exact_mod_cast (hsub.filter _).length_le
  have hmem : degree n G v ∈ List.ofFn (degree n G) := List.mem_ofFn.mpr ⟨v, rfl⟩
  apply hle.trans
  unfold initialMaxDegree
  generalize (List.ofFn (degree n G)) = degrees at hmem ⊢
  have hfold (L : List ℝ) (a : ℝ) : a ≤ L.foldl max a := by
    induction L generalizing a with
    | nil => rfl
    | cons x xs ih => exact (le_max_left a x).trans (ih _)
  have ha (L : List ℝ) (a x : ℝ) (hx : x ∈ L) : x ≤ L.foldl max a := by
    induction L generalizing a with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact (le_max_right a x).trans (hfold ys _)
      · exact ih _ h
  exact ha degrees 0 _ hmem

theorem vertexCount_le_twice_edgeCount (n : ℕ) (G : Graph) (η : ℝ)
    (hctx : SamplingContext n G η) : n ≤ 2 * G.length := by
  classical
  have hn : 2 ≤ n := hctx.2.2.1
  have hConn := hctx.2.2.2.1
  let endpoints := G.flatMap (fun e => [e.u, e.v])
  have hend (u : Fin n) : u.val ∈ endpoints := by
    have hex : ∃ v : Fin n, u ≠ v := by
      let z : Fin n := ⟨0, by omega⟩
      let o : Fin n := ⟨1, by omega⟩
      by_cases h : u = z
      · refine ⟨o, ?_⟩
        rw [h]
        exact fun hzo => Nat.zero_ne_one (congrArg Fin.val hzo)
      · exact ⟨z, h⟩
    obtain ⟨v, hv⟩ := hex
    rcases (hConn u v).cases_head with h | ⟨w, hw, _⟩
    · exact (hv h).elim
    by_contra h
    have hne (e : Edge) (he : e ∈ G) : e.u ≠ u.val ∧ e.v ≠ u.val := by
      constructor <;> intro heq <;> apply h <;>
        exact List.mem_flatMap.mpr ⟨e, he, by simp [heq]⟩
    unfold pairWeights at hw
    have hzeros : G.map (fun e => if (e.u = u.val ∧ e.v = w.val) ∨
        (e.v = u.val ∧ e.u = w.val) then e.weight else 0) = G.map (fun _ => (0 : ℝ)) := by
      apply List.map_congr_left
      intro e he
      obtain ⟨h₁, h₂⟩ := hne e he
      simp [h₁, h₂]
    rw [hzeros] at hw
    simp at hw
  have hsub : Finset.range n ⊆ endpoints.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hend ⟨i, Finset.mem_range.mp hi⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hlen : endpoints.length = 2 * G.length := by
    dsimp [endpoints]
    induction G with
    | nil => simp
    | cons e es ih => simp [ih]; omega
  exact hcard.trans (hlen ▸ List.toFinset_card_le endpoints)

/-- The available labels are one per initial edge and two per vertex. -/
theorem fixedTranscript_count (n m r : ℕ) (hn : n ≤ 2 * m) (hm : 5 ≤ m) :
    Fintype.card (Fin r → RefreshTranscriptOp n m) ≤ m ^ (2 * r) := by
  unfold RefreshTranscriptOp
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, pow_mul]
  apply Nat.pow_le_pow_left
  have h : m + n * 2 ≤ 5 * m := by omega
  exact h.trans (by nlinarith : 5 * m ≤ m ^ 2)

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

theorem adjacency_freedman_constants (n m : ℕ) (η Δ p : ℝ)
    (hm : 3 ≤ m) (hn : n ≤ 2 * m) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hΔ : 0 < Δ) (hp : 0 < p) (hlog : 1 ≤ Real.log m)
    (hrate : p = 10 ^ 4 * Δ⁻¹ * η⁻¹ ^ 2 * Real.log m ^ 2) :
    2 * (n : ℝ) * (((8 * m ^ 2 : ℕ) : ℝ) + 1) *
      freedmanFactor p⁻¹ (44 * Δ * Real.log m / p) (η * Δ / 2) ≤
      (m : ℝ)⁻¹ ^ 10 := by
  let M := (m : ℝ)
  let L := Real.log M
  have hM3 : 3 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hM : 0 < M := by linarith
  have hL : 0 < L := by linarith
  have hn' : (n : ℝ) ≤ 2 * M := by dsimp [M]; exact_mod_cast hn
  let v := 44 * Δ * L / p
  let τ := η * Δ / 2
  let b := 88 * L + η / 3
  have hb : 0 < b := by unfold b; positivity
  have hden : 2 * v + (2 / 3 : ℝ) * p⁻¹ * τ = Δ * p⁻¹ * b := by
    unfold v τ b
    rw [div_eq_mul_inv]
    ring
  have hden' : 0 < Δ * p⁻¹ * b := by positivity
  have hfrac : τ ^ 2 / (Δ * p⁻¹ * b) = 2500 * L ^ 2 / b := by
    calc
      _ = η ^ 2 * Δ * p / (4 * b) := by
        unfold τ
        field_simp [hΔ.ne', hp.ne', hb.ne'] <;> ring
      _ = _ := by
        change η ^ 2 * Δ * p / (4 * b) = 2500 * L ^ 2 / b
        rw [hrate]
        change η ^ 2 * Δ * (10 ^ 4 * Δ⁻¹ * η⁻¹ ^ 2 * L ^ 2) / (4 * b) = _
        field_simp [hΔ.ne', hη.ne', hb.ne'] <;> ring
  have hLb : b ≤ 89 * L := by unfold b; linarith
  have hpow : 17 * L ≤ 2500 * L ^ 2 / b := by
    rw [le_div_iff₀ hb]
    calc
      _ ≤ (17 * L) * (89 * L) := mul_le_mul_of_nonneg_left hLb (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg L]
  have ht : freedmanFactor p⁻¹ v τ ≤ Real.exp (-(17 * L)) := by
    rw [freedmanFactor, hden, if_neg hden'.ne', neg_div, hfrac]
    exact Real.exp_le_exp.mpr (neg_le_neg hpow)
  have hsize : 2 * (n : ℝ) * (((8 * m ^ 2 : ℕ) : ℝ) + 1) ≤ M ^ 7 := by
    have hstep : (((8 * m ^ 2 : ℕ) : ℝ) + 1) ≤ 9 * M ^ 2 := by
      push_cast
      nlinarith
    have h36 : 36 ≤ M ^ 4 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3 by norm_num) hM3 4
      norm_num at h
      linarith
    calc
      _ ≤ 2 * (2 * M) * (9 * M ^ 2) := by gcongr
      _ = 36 * M ^ 3 := by ring
      _ ≤ M ^ 4 * M ^ 3 := mul_le_mul_of_nonneg_right h36 (by positivity)
      _ = _ := by ring
  have hexp : Real.exp (17 * L) = M ^ 17 := by
    simpa [L, Real.exp_log hM] using Real.exp_nat_mul (Real.log M) 17
  change 2 * (n : ℝ) * (((8 * m ^ 2 : ℕ) : ℝ) + 1) * freedmanFactor p⁻¹ v τ ≤ M⁻¹ ^ 10
  calc
    _ ≤ M ^ 7 * Real.exp (-(17 * L)) :=
      mul_le_mul hsize ht (by unfold freedmanFactor; split <;> positivity) (by positivity)
    _ = M⁻¹ ^ 10 := by
      rw [Real.exp_neg, hexp, inv_pow]
      field_simp [hM.ne'] <;> ring

end AdaptiveRefresh.Main

open AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx

private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩

private lemma adjacencyAux_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

private lemma initialMaxDegree_le_length (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G ≤ (G.length : ℝ) := by
  unfold initialMaxDegree
  suffices h : ∀ (l : List ℝ) (a : ℝ), (∀ x ∈ l, x ≤ (G.length : ℝ)) →
      a ≤ (G.length : ℝ) → l.foldl max a ≤ (G.length : ℝ) by
    apply h
    · intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_ofFn.mp hx
      have hdeg : degree n G u = ((incident G u.val).length : ℝ) :=
        adjacencyAux_sum_eq_incident_length n G
          (fun e he =>
            let ⟨hu, hv, huv, _⟩ := hG.2 e he
            ⟨hu, hv, huv, hw e he⟩) u
      rw [hdeg]
      exact Nat.cast_le.mpr (List.length_filter_le _ _)
    · exact Nat.cast_nonneg _
  intro l
  induction l with
  | nil => intro a _ ha; exact ha
  | cons b bs ih =>
    intro a hl ha
    apply ih
    · exact fun x hx => hl x (by simp [hx])
    · exact max_le ha (hl b (by simp))

private lemma nine_lt_log_of_samplingContext {n : ℕ} {G : Graph} {η : ℝ}
    (hctx : SamplingContext n G η) :
    9 < Real.log G.length := by
  have hG := hctx.1
  have hw := hctx.2.1
  have hη_pos : 0 < η := hctx.2.2.2.2.1
  have hη_lt : η < 1 / 2 := hctx.2.2.2.2.2.1
  have hΔ_pos : 0 < initialMaxDegree n G := hctx.2.2.2.2.2.2.1
  have hp_pos : 0 < samplingRate η (initialMaxDegree n G) G.length := hctx.2.2.2.2.2.2.2.1
  have hp_lt : samplingRate η (initialMaxDegree n G) G.length < 1 := hctx.2.2.2.2.2.2.2.2
  have hrate_lt : 10 ^ 4 * (initialMaxDegree n G)⁻¹ * η⁻¹ ^ 2 * Real.log G.length ^ 2 < 1 := by
    simpa [samplingRate] using hp_lt
  have hlog_ne : Real.log G.length ≠ 0 := by
    intro h0
    simp [samplingRate, h0] at hp_pos
  have hm_ge2 : 2 ≤ G.length := by
    by_contra hm_lt
    have hm_le1 : G.length ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with h0 | h1
    · simp [h0] at hlog_ne
    · simp [h1] at hlog_ne
  have hm_pos : (0 : ℝ) < G.length := by exact_mod_cast (by omega : 0 < G.length)
  have hΔ_le_m : initialMaxDegree n G ≤ G.length := initialMaxDegree_le_length n G hG hw
  have hm_inv_le : (G.length : ℝ)⁻¹ ≤ (initialMaxDegree n G)⁻¹ :=
    inv_anti₀ hΔ_pos hΔ_le_m
  have hη_inv : 2 < η⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hη_pos]
    linarith
  have hη_inv2 : 4 < η⁻¹ ^ 2 := by nlinarith
  have hlog2_pos : 0 < Real.log G.length ^ 2 := sq_pos_of_ne_zero hlog_ne
  have h4e4 : 4 * 10 ^ 4 * (G.length : ℝ)⁻¹ * Real.log G.length ^ 2 < 1 := by
    have h1 : 4 * 10 ^ 4 * (G.length : ℝ)⁻¹ * Real.log G.length ^ 2 ≤
        4 * 10 ^ 4 * (initialMaxDegree n G)⁻¹ * Real.log G.length ^ 2 := by
      gcongr
    have h2 : 4 * 10 ^ 4 * (initialMaxDegree n G)⁻¹ * Real.log G.length ^ 2 <
        10 ^ 4 * (initialMaxDegree n G)⁻¹ * η⁻¹ ^ 2 * Real.log G.length ^ 2 := by
      have hpos_factor : 0 < 10 ^ 4 * (initialMaxDegree n G)⁻¹ * Real.log G.length ^ 2 := by positivity
      nlinarith
    linarith
  have hm_gt : 40000 * Real.log G.length ^ 2 < (G.length : ℝ) := by
    rw [← div_lt_one hm_pos]
    calc
      (40000 * Real.log G.length ^ 2) / (G.length : ℝ)
        = 4 * 10 ^ 4 * (G.length : ℝ)⁻¹ * Real.log G.length ^ 2 := by ring
      _ < 1 := h4e4
  have hlog_ge2 : Real.log 2 ≤ Real.log G.length :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm_ge2)
  have hlog2_lb : (0.69 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_sq_lb : (0.4761 : ℝ) < Real.log G.length ^ 2 := by nlinarith
  by_contra hle9
  push Not at hle9
  have hexp_le : (G.length : ℝ) ≤ Real.exp 9 := by
    rw [← Real.exp_log hm_pos]
    exact Real.exp_le_exp.mpr hle9
  have hexp1 : Real.exp 1 < (2.8 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp9 : Real.exp 9 < (2.8 : ℝ) ^ 9 := by
    have h9 : Real.exp 9 = Real.exp (((9 : ℕ) : ℝ) * 1) := by norm_num
    rw [h9, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hpow9 : (2.8 : ℝ) ^ 9 < 19000 := by norm_num
  linarith

private lemma abs_diag_entry_le_opNorm {n : ℕ} (f : Fin n → ℝ) (v : Fin n) :
    |f v| ≤ opNorm (Matrix.diagonal f) := by
  let e : Fin n → ℝ := Pi.single v 1
  let ve : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 e
  have hnorm : ‖ve‖ = 1 := by
    have hsq1 : ∀ x : Fin n, e x ^ 2 = if x = v then 1 else 0 := by
      intro x
      by_cases hx : x = v <;> simp [e, hx]
    have hsq : ‖ve‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ve, Real.norm_eq_abs, sq_abs, hsq1]
    nlinarith [norm_nonneg ve]
  have hinner : f v = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ ve
      (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve) := by
    have h1 : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ ve
        (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve) =
        e ⬝ᵥ Matrix.mulVec (Matrix.diagonal f) e :=
      Matrix.inner_toEuclideanCLM (Matrix.diagonal f) ve ve
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hterm : ∀ x : Fin n,
        e x * (f x * e x) = if x = v then f v else 0 := by
      intro x
      by_cases hx : x = v <;> simp [e, hx]
    simp [hterm]
  rw [hinner]
  have hcs := abs_real_inner_le_norm ve (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve)
  have hop := (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f)).le_opNorm ve
  calc
    |@inner ℝ (EuclideanSpace ℝ (Fin n)) _ ve (Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve)|
      ≤ ‖ve‖ * ‖Matrix.toEuclideanCLM.toFun (Matrix.diagonal f) ve‖ := hcs
    _ ≤ ‖ve‖ * (opNorm (Matrix.diagonal f) * ‖ve‖) :=
        mul_le_mul_of_nonneg_left hop (norm_nonneg ve)
    _ = opNorm (Matrix.diagonal f) := by rw [hnorm]; ring


/-- Small counter error keeps the true counter strictly below the stopping threshold. -/
theorem counterError_budget_of_accuracy (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hGood : opNorm (counterError (refreshRun n G η t false S ω i)) ≤
      42 * initialMaxDegree n G * Real.log G.length) :
    ∀ v, (refreshRun n G η t false S ω i).trueCounter v ≤ 44 * initialMaxDegree n G * Real.log G.length := by
  intro v
  let s := refreshRun n G η t false S ω i
  let Δ := initialMaxDegree n G
  let L := Real.log G.length
  have hΔ : 0 < Δ := hctx.2.2.2.2.2.2.1
  have hL : 9 < L := nine_lt_log_of_samplingContext hctx
  have hScaled := mul_lt_mul_of_pos_left hL hΔ
  have hPos : 0 < Δ * L := mul_pos hΔ (by linarith)
  have hEst : s.estimated v < 9 * Δ := estimated_counter n G η t hctx S ω i v
  have hDiag := abs_diag_entry_le_opNorm (fun u => s.trueCounter u - s.estimated u) v
  change |s.trueCounter v - s.estimated v| ≤ opNorm (counterError s) at hDiag
  have hDiff : s.trueCounter v - s.estimated v ≤ 42 * Δ * L :=
    (le_abs_self _).trans (hDiag.trans hGood)
  change s.trueCounter v ≤ 44 * Δ * L
  nlinarith

theorem samplingContext_log_length_gt_nine {n : ℕ} {G : Graph} {η : ℝ}
    (hctx : SamplingContext n G η) : 9 < Real.log G.length :=
  nine_lt_log_of_samplingContext hctx

end AdaptiveRefresh.Main

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace AdaptiveRefresh.Main

theorem refresh_variance_nonneg (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (v : Fin n) :
    0 ≤ (refreshRun n G η t false S ω i).variance v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let s := refreshRun n G η t false S ω i
    let p := samplingRate η (initialMaxDegree n G) G.length
    let a := counterRunControl (n := n) G η t S i ω
    have hs : refreshRun n G η t false S ω (i + 1) =
        applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl n G η t S ω i s
    change 0 ≤ s.variance v at ih
    rw [hs]
    cases a with
    | idle | stop => exact ih
    | sample e es =>
      change 0 ≤ s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0
      apply add_nonneg ih
      have hp : 0 ≤ p := hctx.2.2.2.2.2.2.2.1.le
      split <;> positivity
    | refresh u flag id =>
      cases id <;> by_cases hv : v = u <;>
        simp [applyCounterControl, contract, Function.update_apply, counterWithDeletion, hv, ih]

theorem samplingContext_three_edges {n : ℕ} {G : Graph} {η : ℝ}
    (hctx : SamplingContext n G η) : 3 ≤ G.length := by
  have hlog := samplingContext_log_length_gt_nine hctx
  have hm : (0 : ℝ) < G.length := by
    have hne : G.length ≠ 0 := fun h => by norm_num [h] at hlog
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have he := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hm] at he
  have h := Real.add_one_le_exp 9
  exact_mod_cast (show (3 : ℝ) ≤ G.length by linarith)

theorem variance_horizon_from_counter_bound (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ)
    (hrefresh : ω ∈ refreshCountGood n G η t S) (hcounter : ω ∈ trueCounterGood n G η t S) :
    (refreshRun n G η t false S ω (refreshStepHorizon G)).stopped = true ∧
    ∀ i ≤ refreshStepHorizon G,
      opNorm (Matrix.diagonal (refreshRun n G η t false S ω i).variance) ≤
        adjacencyVarianceBound n G η := by
  let Δ := initialMaxDegree n G
  let p := samplingRate η Δ G.length
  let L := Real.log G.length
  have hΔ : 0 ≤ Δ := hctx.2.2.2.2.2.2.1.le
  have hp : 0 < p := hctx.2.2.2.2.2.2.2.1
  have hL : 1 ≤ L := by linarith [samplingContext_log_length_gt_nine hctx]
  have hv : 0 ≤ adjacencyVarianceBound n G η := by
    unfold adjacencyVarianceBound
    change 0 ≤ 44 * Δ * L / p
    have : 0 ≤ L := by linarith
    positivity
  obtain ⟨hbefore, hstop⟩ := capped_refresh_run_before_and_stops n G η t hctx S ω hrefresh
  refine ⟨hstop, fun i _ => ?_⟩
  change ‖(Matrix.diagonal (refreshRun n G η t false S ω i).variance :
    Matrix (Fin n) (Fin n) ℝ)‖ ≤ adjacencyVarianceBound n G η
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hv).mpr
  intro v
  rw [Real.norm_eq_abs, abs_of_nonneg (refresh_variance_nonneg n G η t hctx S ω i v)]
  have hbound := variance_counter n G η t hctx S false ω i v
  have hc := ((hcounter i (hbefore i)).1 v).trans (hcounter i (hbefore i)).2
  have hscale : Δ ≤ Δ * L := by
    simpa using mul_le_mul_of_nonneg_left hL hΔ
  have htc : (refreshRun n G η t false S ω i).trueCounter v + Δ ≤ 44 * Δ * L := by
    change (refreshRun n G η t false S ω i).trueCounter v < 43 * Δ * L at hc
    linarith
  calc
    _ ≤ p⁻¹ * ((refreshRun n G η t false S ω i).trueCounter v + Δ) := hbound
    _ ≤ p⁻¹ * (44 * Δ * L) := mul_le_mul_of_nonneg_left htc (inv_nonneg.mpr hp.le)
    _ = adjacencyVarianceBound n G η := by
      unfold adjacencyVarianceBound
      change p⁻¹ * (44 * Δ * L) = 44 * Δ * L / p
      rw [div_eq_mul_inv, mul_comm]

theorem adjacency_and_termination_continuous_proof
    (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (hctx : SamplingContext n G η)
    (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤
      continuousTapeLaw (adjacencyAndTerminationGood n G η t S) := by
  let Δ := initialMaxDegree n G
  let p := samplingRate η Δ G.length
  have hm := samplingContext_three_edges hctx
  have hη : 0 < η := hctx.2.2.2.2.1
  have hη1 : η < 1 / 2 := hctx.2.2.2.2.2.1
  have hΔ : 0 < Δ := hctx.2.2.2.2.2.2.1
  have hp : 0 < p := hctx.2.2.2.2.2.2.2.1
  have hp1 : p < 1 := hctx.2.2.2.2.2.2.2.2
  have hpRate : p = 10 ^ 4 * Δ⁻¹ * η⁻¹ ^ 2 * Real.log G.length ^ 2 := by
    have hr : 10 ^ 4 * Δ⁻¹ * η⁻¹ ^ 2 * Real.log G.length ^ 2 < 1 := by
      simpa [p, samplingRate] using hp1
    unfold p samplingRate
    exact min_eq_right hr.le
  have hlog : 1 ≤ Real.log G.length := by linarith [samplingContext_log_length_gt_nine hctx]
  refine adjacency_joint_from_existing_bounds n G η t hctx S hS hm
    (true_counter_continuous n G η t hctx S hS) ?_
    (variance_horizon_from_counter_bound n G η t hctx S)
  refine adjacency_tail_from_Freedman n G η t hctx S hS ?_ ?_
  · unfold adjacencyVarianceBound
    have : 0 ≤ Real.log G.length := by linarith
    change 0 ≤ 44 * Δ * Real.log G.length / p
    positivity
  · exact adjacency_freedman_constants n G.length η Δ p hm
      (vertexCount_le_twice_edgeCount n G η hctx) hη hη1 hΔ hp hlog hpRate

end AdaptiveRefresh.Main

open MeasureTheory AdaptiveRefresh.Main

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true ∧
      ∀ i : ℕ, opNorm (adjacencyError (refreshRun n G η t false S ω i)) ≤
        η * initialMaxDegree n G / 2} :=
  adjacency_and_termination_continuous_proof n G η t hctx S hS
