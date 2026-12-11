-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.CoupledInput.reference_query_eq
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:32:50.864143+00:00
-- url     : https://prove2.me/submissions/1c4c2c58-a079-4eb3-9165-b79dc2447602

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay
end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem onlineStep_drawCount_mono (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.history.2.2.length ≤ (onlineStep P n m b T η G dec S ω s).history.2.2.length := by
  unfold onlineStep
  dsimp only
  split
  · exact le_rfl
  · split <;> first | exact le_rfl | simp only [List.length_append,List.length_singleton]; omega | skip
    split
    · exact le_rfl
    · split <;> exact le_rfl

private theorem onlineStep_tape_congr (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω τ : ℕ → ℝ) (s : InteractionState)
    (h : ∀ i < (onlineStep P n m b T η G dec S ω s).history.2.2.length, τ i = ω i) :
    onlineStep P n m b T η G dec S τ s = onlineStep P n m b T η G dec S ω s := by
  unfold onlineStep at h ⊢
  dsimp only at h ⊢
  split <;> rename_i active
  · rfl
  · split <;> try rfl
    rename_i d fetched
    simp only [if_neg active,fetched,List.length_append,List.length_singleton] at h
    rw [h s.history.2.2.length (by omega)]

private theorem interaction_tape_agree (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (k : ℕ) (ω τ : ℕ → ℝ)
    (h : ∀ i < (interaction P n m b T η G dec S ω k).history.2.2.length, τ i = ω i) :
    interaction P n m b T η G dec S τ k = interaction P n m b T η G dec S ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let v := interaction P n m b T η G dec S ω k
    let step := onlineStep P n m b T η G dec S
    unfold interaction at h
    rw [Function.iterate_succ_apply'] at h
    change ∀ i < (step ω v).history.2.2.length, τ i = ω i at h
    have he := ih (fun i hi => h i (hi.trans_le (onlineStep_drawCount_mono P n m b T η G dec S ω v)))
    change (onlineStep P n m b T η G dec S τ)^[k+1] _ = (step ω)^[k+1] _
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change step τ (interaction P n m b T η G dec S τ k) = step ω v
    rw [he]
    exact onlineStep_tape_congr P n m b T η G dec S ω τ v h

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem refreshRun_eq_of_stopped (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j)
    (h : (budgetRefreshRun K m n G η t false S ω i).stopped = true) :
    budgetRefreshRun K m n G η t false S ω j = budgetRefreshRun K m n G η t false S ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, budgetRefreshRun, ih]
    simp [budgetRefreshStep, h]

end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem referenceGapIndex_le (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) :
    referenceGapIndex q ω length ≤ length := by
  unfold referenceGapIndex
  split
  · next h => exact (Nat.find_spec h).1.le
  · rfl

private theorem referenceGapIndex_eq_iff (q : ℝ) (ω : ℕ → ℝ) {length j : ℕ} (hj : j ≤ length) :
    referenceGapIndex q ω length = j ↔
      (∀ i < j, 1-q ≤ ω i) ∧ (j < length → ω j < 1-q) := by
  classical
  unfold referenceGapIndex
  split
  next h =>
    have hs := Nat.find_spec h
    constructor
    · intro he
      refine ⟨?_,fun _ => he ▸ hs.2⟩
      intro i hi
      by_contra! hn
      have hm := Nat.find_min' h ⟨hi.trans_le hj,hn⟩
      omega
    · rintro ⟨hf,ht⟩
      have hj' : j < length := by
        by_contra! hh
        exact (not_lt_of_ge (hf _ (hs.1.trans_le hh))) hs.2
      refine le_antisymm (Nat.find_min' h ⟨hj',ht hj'⟩) ?_
      by_contra! hn
      exact (not_lt_of_ge (hf _ hn)) hs.2
  next h =>
    constructor
    · intro he
      subst j
      exact ⟨fun i hi => le_of_not_gt (fun hn => h ⟨i,hi,hn⟩),
        fun hj => (lt_irrefl _ hj).elim⟩
    · rintro ⟨_,ht⟩
      exact le_antisymm (le_of_not_gt fun hj => h ⟨j,hj,ht hj⟩) hj

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem adaptiveStep_tail (q : ℝ) (k : ℕ) (ω : ℕ → ℝ) (i : ℕ) :
    (adaptiveStep q k ω).2 i = ω (adaptiveReadCount q k ω+i) := by cases k <;> rfl

/-- Finishing the read by arbitrary values beyond its consumed prefix
preserves both the encoded real and the read count. -/
private theorem adaptiveStep_prefix (q : ℝ) (mode : ℕ) (ω τ : ℕ → ℝ)
    (h : ∀ i < adaptiveReadCount q mode ω, τ i = ω i) :
    adaptiveReadCount q mode τ = adaptiveReadCount q mode ω ∧
    (adaptiveStep q mode τ).1 = (adaptiveStep q mode ω).1 := by
  cases mode with
  | zero => exact ⟨rfl,h 0 (adaptiveReadCount_pos _ _ _)⟩
  | succ k =>
    let j := referenceGapIndex q ω (k+1)
    have hj : j ≤ k+1 := referenceGapIndex_le _ _ _
    have spec := (referenceGapIndex_eq_iff q ω hj).mp (rfl : referenceGapIndex q ω (k+1) = j)
    have hn : adaptiveReadCount q (k+1) ω = min (j+1) (k+1) := rfl
    have he : referenceGapIndex q τ (k+1) = j := by
      apply (referenceGapIndex_eq_iff q τ hj).mpr
      exact ⟨fun i hi => (h i (by rw [hn]; omega)) ▸ spec.1 i hi,
        fun ht => (h j (by rw [hn]; omega)) ▸ spec.2 ht⟩
    have h0 := h 0 (adaptiveReadCount_pos _ _ _)
    change min (referenceGapIndex q τ (k+1)+1) (k+1) = _ ∧
      referenceGapDraw q τ (k+1) = referenceGapDraw q ω (k+1)
    simp [adaptiveReadCount,gapStepConsumed,referenceGapDraw,he,h0,j]

/-- At a strategy query, the reference history contains enough raw draws
to reconstruct every earlier RAM draw, regardless of the unread tape. -/
private theorem adaptiveTape_prefix_replay {σ : Type*} (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ)
    (k : ℕ) (st : σ) (ω τ : ℕ → ℝ)
    (h : ∀ i < referenceCursor q mode next k st ω, τ i = ω i) :
    referenceCursor q mode next k st τ = referenceCursor q mode next k st ω ∧
    ∀ (extra extra' i : ℕ), i < k →
      adaptiveTapeCoupling q mode next (k+extra) st τ i =
      adaptiveTapeCoupling q mode next (k+extra') st ω i := by
  induction k generalizing st ω τ with
  | zero => exact ⟨rfl,by omega⟩
  | succ k ih =>
    let read := adaptiveReadCount q (mode st) ω
    let w := adaptiveStep q (mode st) ω
    let t := adaptiveStep q (mode st) τ
    change ∀ i < read + referenceCursor q mode next k (next st w.1) w.2, τ i = ω i at h
    obtain ⟨hr,hy⟩ := adaptiveStep_prefix q (mode st) ω τ (fun i hi => h i (by omega))
    change t.1 = w.1 at hy
    have htail (i) (hi : i < referenceCursor q mode next k (next st w.1) w.2) : t.2 i = w.2 i := by
      change (adaptiveStep q (mode st) τ).2 i = (adaptiveStep q (mode st) ω).2 i
      rw [adaptiveStep_tail,adaptiveStep_tail,hr]
      exact h (read+i) (by omega)
    obtain ⟨hend,hdraws⟩ := ih (next st w.1) w.2 t.2 htail
    constructor
    · change adaptiveReadCount q (mode st) τ + referenceCursor q mode next k (next st t.1) t.2 = _
      rw [hr,hy,hend]; rfl
    · intro extra extra' i hi
      rw [Nat.succ_add,Nat.succ_add]
      cases i with
      | zero => exact hy
      | succ i =>
        change adaptiveTapeCoupling q mode next (k+extra) (next st t.1) t.2 i = _
        rw [hy]
        exact hdraws extra extra' i (by omega)

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ref_step_reads {K m n T i : ℕ} {G : Graph} {η : ℝ} {exact : Bool}
    {S : Strategy} {ω : ℕ → ℝ} {s : RefreshState n}
    (h : (budgetRefreshStep K m n G η T exact S ω i s).stopped = false) :
    s.stopped = false ∧
    (budgetRefreshStep K m n G η T exact S ω i s).history.2.2 = s.history.2.2 ++ [ω i] := by
  cases hstop : s.stopped with
  | true => simp [budgetRefreshStep,hstop] at h
  | false =>
    refine ⟨rfl,?_⟩
    simp only [budgetRefreshStep,hstop,Bool.false_eq_true,↓reduceIte] at h ⊢
    split at h <;> rename_i hp _ <;> try rfl
    all_goals
      repeat' first | split at h | contradiction
      all_goals first | rfl | simp_all [contract] <;> simp [show ¬ T ≤ s.deletions by omega]

private theorem reference_history_before_stop (K m n T : ℕ) (G : Graph) (η : ℝ) (exact : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hr : (budgetRefreshRun K m n G η T exact S ω i).stopped = false) :
    (budgetRefreshRun K m n G η T exact S ω i).history.2.2 = (List.range i).map ω := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ⟨hs,ht⟩ := ref_step_reads hr
    rw [budgetRefreshRun,ht,ih hs,List.range_succ,List.map_append,List.map_singleton]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory Filter

open scoped Topology

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem exists_after_history {σ : Type*} (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ)
    (st : σ) (xs : List ℝ) : ∃ k, xs.length < referenceCursor q mode next k st (paddedRefTape xs) :=
  ⟨xs.length+1,lt_of_lt_of_le (Nat.lt_succ_self _) ((referenceCursor_strict q mode next st _).id_le _)⟩

private theorem decodedDrawCount_exact {σ : Type*} (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ)
    (st : σ) (ω : ℕ → ℝ) (xs : List ℝ) (k : ℕ)
    (hl : xs.length = referenceCursor q mode next k st ω)
    (hx : ∀ i < xs.length, paddedRefTape xs i = ω i) :
    decodedDrawCount q mode next st xs = k := by
  have hc := (adaptiveTape_prefix_replay q mode next k st ω (paddedRefTape xs)
    (fun i hi => hx i (hl.symm ▸ hi))).1
  let m := Nat.find (exists_after_history q mode next st xs)
  have hstrict := referenceCursor_strict q mode next st (paddedRefTape xs)
  have hm : xs.length < referenceCursor q mode next m st (paddedRefTape xs) := Nat.find_spec (exists_after_history q mode next st xs)
  have hk : k < m := hstrict.lt_iff_lt.mp (by rwa [hc,←hl])
  have hm' : m ≤ k+1 := Nat.find_min' _ (by rw [hl,←hc]; exact hstrict (by omega))
  change m-1 = k
  omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

/-- At the first operative yield with this draw count, replay reconstructs the
original update, including a strategy's dependence on the RAM clock. -/
private theorem sampledReplayStrategy_at_query (K n m T N k d : ℕ) (η q : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (hist : History) (hN : d ≤ N) :
    let mode := sampledRAMMode K n m T η G S
    let advance := fun (xs : List ℝ) y => xs ++ [y]
    let P := sampledRefreshProgram K
    let ram := adaptiveTapeCoupling q mode advance N [] ω
    let s := interaction P n m 0 T η G true S ram
    hist.2.2.length = referenceCursor q mode advance d [] ω →
    (∀ i < hist.2.2.length, paddedRefTape hist.2.2 i = ω i) →
    awaitsRAMQuery P (s k) d → (∀ j < k, ¬ awaitsRAMQuery P (s j) d) →
    sampledReplayStrategy K n m T N η q G S hist = S (queryPacket (s k)) := by
  classical
  intro mode advance P ram s hl hx hy hmin
  let xs := hist.2.2
  let τ := adaptiveTapeCoupling q mode advance N [] (paddedRefTape xs)
  let z := interaction P n m 0 T η G true S τ
  have hd := decodedDrawCount_exact q mode advance [] ω xs d hl hx
  have ha := (adaptiveTape_prefix_replay q mode advance d [] ω (paddedRefTape xs)
    (fun i hi => hx i (hl.symm ▸ hi))).2
  have hm : Monotone (fun j => (s j).history.2.2.length) := by
    apply monotone_nat_of_le_succ
    intro j
    dsimp only [s,interaction]
    rw [Function.iterate_succ_apply']
    apply onlineStep_drawCount_mono
  have he (j) (hj : j ≤ k) : z j = s j := by
    apply interaction_tape_agree
    intro i hi
    have hlt := (hi.trans_le (hm hj)).trans_le hy.2.2.1.le
    simpa only [Nat.add_sub_of_le hN] using ha (N-d) (N-d) i hlt
  have hk : awaitsRAMQuery P (z k) d := (he k le_rfl).symm ▸ hy
  have hex : ∃ j, awaitsRAMQuery P (z j) d := ⟨k,hk⟩
  have hf : Nat.find hex = k := by
    apply le_antisymm (Nat.find_min' hex hk)
    by_contra! h
    have hh := Nat.find_spec hex
    rw [he _ h.le] at hh
    exact hmin _ h hh
  change (if h : ∃ j, awaitsRAMQuery P (z j) (decodedDrawCount q mode advance [] xs) then
    S (queryPacket (z (Nat.find h))) else ([],[])) = _
  rw [hd,dif_pos hex,hf,he k le_rfl]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

open scoped Classical

private theorem output_step (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    (onlineStep P n m 0 T η G true S ω s).outputs.length =
      if s.done = false ∧ s.machine.halted = false ∧ P[s.machine.pc]? = some .yield
      then s.outputs.length+1 else s.outputs.length := by
  classical
  by_cases hd : s.done
  · simp [onlineStep,hd]
  by_cases hh : s.machine.halted
  · simp [onlineStep,hh]
  cases he : P[s.machine.pc]? with
  | none => simp [onlineStep,hd,hh,he]
  | some op =>
    cases op <;> simp [onlineStep,hd,hh,he]
    repeat' split
    all_goals simp

private theorem freshQueryCount_from_outputs (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) :
    let run := interaction P n m 0 T η G true S ω
    let out := fun k => (run k).outputs.length
    let count := fun k => (run k).history.2.2.length
    (∀ a b d, a ≤ b → FreshQueryCount P run a d → out b = out a → FreshQueryCount P run b d) ∧
    (∀ a b d, a ≤ b → count a < d → out b = out (a+1) → FreshQueryCount P run b d) ∧
    (∀ k, out k < out (k+1) → awaitsRAMQuery P (run k) (count k)) := by
  classical
  intro run out count
  have hstep (k) : run (k+1) = onlineStep P n m 0 T η G true S ω (run k) := by
    exact Function.iterate_succ_apply' _ _ _
  have ho (k) : out (k+1) = if (run k).done = false ∧ (run k).machine.halted = false ∧
      P[(run k).machine.pc]? = some .yield then out k+1 else out k := by
    change (run (k+1)).outputs.length = _; rw [hstep,output_step]
  have hmo : Monotone out := monotone_nat_of_le_succ (fun k => by rw [ho]; split <;> omega)
  have hmc : Monotone count := monotone_nat_of_le_succ (fun k => by
    change _ ≤ (run (k+1)).history.2.2.length; rw [hstep]; apply onlineStep_drawCount_mono)
  have hinc {k d} (h : awaitsRAMQuery P (run k) d) : out (k+1) = out k+1 := by
    rw [ho,if_pos ⟨h.1,h.2.1,h.2.2.2⟩]
  refine ⟨?_,?_,?_⟩
  · intro a b d _ hf he j hj hy
    by_cases hja : j < a
    · exact hf j hja hy
    have h1 := hmo (show a ≤ j by omega)
    have h2 := hmo (show j+1 ≤ b by omega)
    have h3 := hinc hy
    omega
  · intro a b d _ hd he j hj hy
    by_cases hja : j ≤ a
    · have hm := hmc hja
      have hc : count j = d := hy.2.2.1
      omega
    have h1 := hmo (show a+1 ≤ j by omega)
    have h2 := hmo (show j+1 ≤ b by omega)
    have h3 := hinc hy
    omega
  · intro k hk
    rw [ho] at hk
    split at hk
    · next h => exact ⟨h.1,h.2.1,rfl,h.2.2⟩
    · omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

namespace CoupledInput

variable (e : CoupledInput)

namespace Node

variable {e} (a : Node e)

end Node

private theorem run_add (i k : ℕ) : e.run (i+k) = e.step^[i] (e.run k) :=
  Function.iterate_add_apply _ _ _ _

open AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem Aligned.before_horizon {e} {a : Node e} (h : e.Aligned a) (hs : (e.actual e.horizon).stopped = true) :
    a.index < e.horizon := by
  by_contra! hl
  have he := refreshRun_eq_of_stopped e.K e.m e.n e.G e.η e.T e.strategy e.raw _ _ hl hs
  have hfalse := h.active
  change (e.actual a.index).stopped = false at hfalse
  rw [show e.actual a.index = e.actual e.horizon from he, hs] at hfalse
  contradiction

private theorem Aligned.draws_le_index {e} {a : Node e} (h : e.Aligned a) : a.draws ≤ a.index := by
  rw [← h.cursor]
  exact (referenceCursor_strict e.q e.mode (fun xs y => xs++[y]) [] e.raw).id_le _

end CoupledInput

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

theorem _root_.solution {e : CoupledInput} (a : e.Node) (ha : e.Aligned a)
    (horizon : (e.actual e.horizon).stopped = true) (ky : ℕ) (sY next : InteractionState)
    (hY : e.run (ky+a.clock) = sY) (hn : e.step sY = next)
    (hyhist : sY.history = a.s.history) (hyout : sY.outputs = a.s.outputs)
    (hmore : sY.outputs.length < next.outputs.length) :
    e.strategy (refPacket a.r) = e.S (queryPacket sY) := by
  let clock := ky+a.clock
  have he : e.run (clock+1) = next := by
    rw [show clock+1 = 1+clock by omega,e.run_add,Function.iterate_one,hY]; exact hn
  have hm := freshQueryCount_from_outputs e.P e.n e.m e.T e.η e.G e.S e.ram
  have hc : (e.run clock).history.2.2.length = a.draws := by rw [hY,hyhist]
  have ho : (e.run clock).outputs.length = a.s.outputs.length := congrArg List.length ((congrArg InteractionState.outputs hY).trans hyout)
  have hmore' : (e.run clock).outputs.length < (e.run (clock+1)).outputs.length := by rw [hY,he]; exact hmore
  have hwait : awaitsRAMQuery e.P (e.run clock) a.draws := hc ▸ hm.2.2 clock hmore'
  have hf := hm.1 a.clock clock a.draws (by dsimp [clock]; omega) ha.fresh ho
  have hraw := reference_history_before_stop e.K e.m e.n e.T e.G e.η false e.strategy e.raw a.index ha.active
  change a.r.history.2.2 = (List.range a.index).map e.raw at hraw
  have hN : a.draws ≤ e.N := by
    have hd := ha.draws_le_index; have hi := ha.before_horizon horizon; dsimp only [N]; omega
  have hr := sampledReplayStrategy_at_query e.K e.n e.m e.T e.N clock a.draws e.η e.q e.G e.S e.raw
    (refPacket a.r) hN (by change a.r.history.2.2.length = e.cur a.draws; rw [hraw,ha.cursor]; simp)
    (by intro j hj; change j < a.r.history.2.2.length at hj; rw [hraw] at hj
        change paddedRefTape a.r.history.2.2 j = _; rw [hraw]; simp [paddedRefTape,show j < a.index by simpa using hj])
    hwait hf
  exact hr.trans (congrArg (fun s => e.S (queryPacket s)) hY)

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end


