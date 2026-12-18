-- Prove2me | solution 1 for DynApproxIdx.Main.dynamic_paired_errata_mature_block
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-17T23:39:41.460509+00:00
-- url     : https://prove2.me/submissions/d7c6cbce-3977-4dfd-9bb0-9e36dca92232

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction

set_option autoImplicit false

namespace DynApproxIdx.Main.DelayedDyadicCover

private theorem size_pos (l : ℕ) : 0 < size l := Nat.pow_pos (by decide)

private theorem size_succ (l : ℕ) : size (l+1) = size l * 2 := by simp [size, Nat.pow_succ]

private theorem div_succ (n l : ℕ) : n / size (l+1) = (n / size l) / 2 := by
  rw [size_succ, Nat.div_div_eq_div_mul]

private theorem rank_bounds (n l : ℕ) :
    startRank n l ≤ frontierRank n l ∧
    frontierRank n l - startRank n l ≤ (if l = 0 then 5 else 3) := by
  unfold startRank
  rw [frontierRank]
  cases l with
  | zero =>
    change 2 * (n / 2 - 2) ≤ n ∧ n - 2 * (n / 2 - 2) ≤ 5
    omega
  | succ l =>
    rw [frontierRank, div_succ]
    simp only [Nat.succ_ne_zero, if_false]
    omega

private theorem mem_blocksAt (n l : ℕ) (b : Block) :
    b ∈ blocksAt n l ↔ b.1 = l ∧ startRank n l ≤ b.2 ∧ b.2 < frontierRank n l := by
  have hle := (rank_bounds n l).1
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, ei⟩ := List.mem_range'.mp hk
    simp only [Nat.one_mul] at ei
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, hlo, hhi⟩
    exact List.mem_map.mpr ⟨b.2, List.mem_range'.mpr ⟨b.2-startRank n b.1, by omega, by omega⟩, by simp⟩

private theorem coverFrom_mem (n f l : ℕ) (b : Block) :
    b ∈ coverFrom n f l ↔ l ≤ b.1 ∧ b.1 < l+f ∧ b ∈ blocksAt n b.1 := by
  induction f generalizing l with
  | zero => simp [coverFrom]; omega
  | succ f ih =>
    simp only [coverFrom, List.mem_append, ih]
    constructor
    · rintro (h | ⟨lo,hi,hm⟩)
      · have eq := ((mem_blocksAt n l b).mp h).1
        exact ⟨by omega, by omega, by simpa [eq] using h⟩
      · exact ⟨by omega, by omega, hm⟩
    · rintro ⟨lo,hi,hm⟩
      by_cases eq : b.1 = l
      · exact Or.inl (by simpa [eq] using hm)
      · exact Or.inr ⟨by omega, by omega, hm⟩

private theorem cover_mature (n : ℕ) (b : Block) (hb : b ∈ cover n) (nonbase : b.1 ≠ 0) :
    (b.2+3)*size b.1 ≤ n := by
  have hr := ((mem_blocksAt n b.1 b).mp ((coverFrom_mem n _ 0 b).mp hb).2.2).2.2
  have hle : b.2+3 ≤ n / size b.1 := by
    cases h : b.1 with
    | zero => exact (nonbase h).elim
    | succ l => simp [h, frontierRank] at hr ⊢; omega
  exact (Nat.le_div_iff_mul_le (size_pos b.1)).1 hle

private theorem phase_finished (n : ℕ) (b : Block) (phase : ℕ)
    (h : phaseStart b (phase+1) ≤ n) : phaseSlots n b phase = size b.1 := by
  have next : phaseStart b (phase+1) = phaseStart b phase + size b.1 := by
    simp [phaseStart, Nat.add_assoc, Nat.add_mul]
  unfold phaseSlots
  omega

end DynApproxIdx.Main.DelayedDyadicCover

namespace DynApproxIdx.Main.ErrataRebuild

open DelayedDyadicCover

private theorem initial_invariant {members early : Finset ℕ} (h : early ⊆ members) :
    Invariant (initial members early) := by
  refine ⟨Finset.nodup_toList _, ?_, ?_⟩ <;> simpa [initial]

private theorem step_invariant {s : State} (h : Invariant s) (a : Action)
    (hv : match a with | .erase id => id ∈ s.reference | _ => True) :
    Invariant (step s a) := by
  obtain ⟨hn, hsub, href⟩ := h
  cases a with
  | idle => exact ⟨hn, hsub, href⟩
  | insertionTick =>
    cases hp : s.pending with
    | nil => simpa only [step, hp] using (show Invariant s from ⟨hn, hsub, href⟩)
    | cons id rest =>
        rw [hp, List.nodup_cons] at hn
        refine ⟨?_, ?_, ?_⟩
        · simpa only [step, hp] using hn.2
        · intro j hj
          simp only [step, hp] at hj
          have hm := List.mem_toFinset.mp hj
          have hne : j ≠ id := by
            intro he
            exact hn.1 (he ▸ hm)
          have hphysical := hsub (show j ∈ s.pending.toFinset by
            rw [hp]
            exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ hm))
          simpa only [step, hp, Finset.mem_erase] using And.intro hne hphysical
        · simp only [step, hp]
          rw [href, hp]
          ext j
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
  | erase id =>
    have hp : id ∉ s.pending.toFinset := (Finset.mem_sdiff.mp (href ▸ hv)).2
    refine ⟨hn, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ id := by
        intro he
        exact hp (he ▸ hj)
      exact Finset.mem_erase.mpr ⟨hne, hsub hj⟩
    · change s.reference.erase id = s.physical.erase id \ s.pending.toFinset
      rw [href]
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      tauto

private theorem run_invariant {s : State} {as : List Action} (h : Invariant s) (hv : Valid s as) :
    Invariant (run s as) := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih => exact ih (step_invariant h a hv.1) hv.2

private theorem pending_after (s : State) (as : List Action) :
    (run s as).pending = s.pending.drop (ticks as) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [run, ih]
    cases a with
    | idle => rfl
    | erase _ => rfl
    | insertionTick =>
        cases h : s.pending <;> simp only [step, ticks, h, Nat.add_comm 1, List.drop_nil, List.drop_succ_cons]

private theorem reference_after (s : State) (as : List Action) :
    (run s as).reference = s.reference \ erased as := by
  induction as generalizing s with
  | nil => simp [run, erased]
  | cons a as ih =>
    rw [run, ih]
    cases a with
    | idle => rfl
    | insertionTick => cases h : s.pending <;> simp [step, erased, h]
    | erase id =>
        ext j
        simp only [step, erased, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto

private theorem third_block_ready {members early : Finset ℕ} {as : List Action}
    (hsub : early ⊆ members) (hvalid : Valid (initial members early) as)
    (hticks : members.card ≤ ticks as) :
    (run (initial members early) as).pending=[] ∧
    (run (initial members early) as).physical = members \ (early ∪ erased as) := by
  have hp : (run (initial members early) as).pending=[] := by
    rw [pending_after]
    apply List.drop_eq_nil_of_le
    simpa [initial] using (Finset.card_le_card hsub).trans hticks
  have href := (run_invariant (initial_invariant hsub) hvalid).2.2
  rw [hp] at href
  simp only [List.toFinset_nil, Finset.sdiff_empty] at href
  have hspec := reference_after (initial members early) as
  refine ⟨hp, href.symm.trans ?_⟩
  rw [hspec]
  ext j
  simp only [initial, Finset.mem_sdiff, Finset.mem_union]
  tauto

private theorem buildDuring_eq_iterate {Builder : Type} (advance : Builder → Builder) (quota : ℕ)
    (s : Builder) (as : List Action) :
    buildDuring advance quota s as = advance^[quota * ticks as] s := by
  induction as generalizing s with
  | nil => simp [buildDuring, ticks]
  | cons a as ih =>
    cases a with
    | idle => exact ih s
    | erase id => exact ih s
    | insertionTick =>
        simp only [buildDuring, ticks]
        rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm quota, Function.iterate_add_apply]

private theorem second_block_ready {Builder : Type} (advance : Builder → Builder)
    (finished : Builder → Prop) (stable : ∀ b, finished b → finished (advance b))
    (quota cap : ℕ) (s : Builder) (as : List Action)
    (hticks : cap ≤ ticks as) (hbuild : ∃ work ≤ quota*cap, finished (advance^[work] s)) :
    finished (buildDuring advance quota s as) := by
  obtain ⟨work, hwork, hdone⟩ := hbuild
  have hle : work ≤ quota*ticks as := hwork.trans (Nat.mul_le_mul_left _ hticks)
  have extra (n : ℕ) : finished (advance^[n] (advance^[work] s)) := by
    induction n with
    | zero => exact hdone
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact stable _ ih
  rw [buildDuring_eq_iterate, ← Nat.sub_add_cancel hle, Function.iterate_add_apply]
  exact extra _

private theorem target_mem {s : State} (h : Invariant s) (a : Action)
    (hv : match a with | .erase id => id ∈ s.reference | _ => True)
    {id : ℕ} (he : target s a=some id) : id ∈ s.physical := by
  cases a with
  | idle => simp [target] at he
  | erase j =>
      have hij : j=id := Option.some.inj he
      rw [← hij, h.2.2] at *
      exact (Finset.mem_sdiff.mp hv).1
  | insertionTick =>
      apply h.2.1
      rw [List.mem_toFinset]
      exact List.mem_of_head? he

private theorem step_physical (s : State) (a : Action) :
    (step s a).physical = (target s a).elim s.physical s.physical.erase := by
  cases a with
  | insertionTick => cases h : s.pending <;> simp [step, target, h]
  | erase _ => rfl
  | idle => rfl

private theorem replayBlock_represents {Backend : Type} (erase : Backend → ℕ → Backend)
    (Represents : Backend → Finset ℕ → Prop)
    (execute : ∀ b live id, Represents b live → id ∈ live → Represents (erase b id) (live.erase id))
    {as : List Action} {s : State} {b : Backend}
    (hinv : Invariant s) (hv : Valid s as) (hrep : Represents b s.physical) :
    Represents (replayBlock erase s b as) (run s as).physical := by
  induction as generalizing s b with
  | nil => exact hrep
  | cons a as ih =>
      have hrep' : Represents ((target s a).elim b (erase b)) (step s a).physical := by
        rw [step_physical]
        cases he : target s a with
        | none => exact hrep
        | some id => exact execute b s.physical id hrep (target_mem hinv a hv.1 he)
      exact ih (step_invariant hinv a hv.1) hv.2 hrep'

private theorem ticks_range (lo hi clock : ℕ) (history : List Action) :
    ticks (actionsAt (fun n => lo ≤ n ∧ n < hi) clock history) =
      min hi (clock + ticks history) - max lo clock := by
  induction history generalizing clock with
  | nil => simp [actionsAt, ticks]
  | cons a as ih =>
      cases a with
      | insertionTick =>
          by_cases h : lo ≤ clock ∧ clock < hi
          · simp [actionsAt, h, actionClock, ticks, ih]
            omega
          · simp only [actionsAt, h, if_false, actionClock, ticks, ih]
            omega
      | idle =>
          by_cases h : lo ≤ clock ∧ clock < hi <;>
            simp [actionsAt, h, actionClock, ticks, ih]
      | erase id =>
          by_cases h : lo ≤ clock ∧ clock < hi <;>
            simp [actionsAt, h, actionClock, ticks, ih]

private theorem ticks_phaseActions (b : Block) (phase : ℕ) (history : List Action) :
    ticks (phaseActions b phase history) = phaseSlots (ticks history) b phase := by
  have next : phaseStart b (phase+1) = phaseStart b phase + size b.1 := by
    simp [phaseStart, Nat.add_assoc, Nat.add_mul]
  simp only [phaseActions, ticks_range, Nat.zero_add, Nat.max_zero, phaseSlots, next]
  omega

@[simp] private theorem ticks_blockHistory (members : Finset ℕ) (history : List Action) :
    ticks (blockHistory members history) = ticks history := by
  induction history with
  | nil => rfl
  | cons a as ih =>
      cases a with
      | insertionTick => simp [blockHistory, ticks, ih]
      | idle => exact ih
      | erase id => by_cases h : id ∈ members <;> simp [blockHistory, h, ticks, ih]

private theorem erased_actionsAt_subset (keep : ℕ → Prop) [DecidablePred keep]
    (clock : ℕ) (as : List Action) : erased (actionsAt keep clock as) ⊆ erased as := by
  induction as generalizing clock with
  | nil => exact fun _ h => h
  | cons a as ih =>
      by_cases h : keep clock
      · cases a with
        | insertionTick => simpa [actionsAt, h, erased, actionClock] using ih (clock+1)
        | idle => simpa [actionsAt, h, erased, actionClock] using ih clock
        | erase id =>
            simpa only [actionsAt, h, if_true, erased, actionClock] using
              Finset.insert_subset_insert id (ih clock)
      · cases a with
        | insertionTick => simpa [actionsAt, h, erased, actionClock] using ih (clock+1)
        | idle => simpa [actionsAt, h, erased, actionClock] using ih clock
        | erase id =>
            simpa only [actionsAt, h, if_false, erased, actionClock] using
              (ih clock).trans (Finset.subset_insert id (erased as))

private theorem erased_blockHistory (members : Finset ℕ) (history : List Action) :
    erased (blockHistory members history) = members ∩ erased history := by
  induction history with
  | nil => simp [blockHistory, erased]
  | cons a as ih =>
      cases a with
      | insertionTick => exact ih
      | idle => exact ih
      | erase id =>
          by_cases h : id ∈ members <;>
            simp only [blockHistory, h, if_true, if_false, erased, ih] <;>
            ext j <;> simp only [Finset.mem_inter, Finset.mem_insert] <;>
            by_cases e : j = id <;> simp_all

private theorem erased_clock_partition (lo hi clock : ℕ) (hlo : lo ≤ hi) (history : List Action) :
    erased (actionsAt (fun n => n < lo) clock history) ∪
      erased (actionsAt (fun n => lo ≤ n ∧ n < hi) clock history) ∪
      erased (actionsAt (fun n => hi ≤ n) clock history) =
      erased history := by
  induction history generalizing clock with
  | nil => simp [actionsAt, erased]
  | cons a as ih =>
      by_cases h₁ : clock < lo
      · have h₂ : ¬(lo ≤ clock ∧ clock < hi) := by omega
        have h₃ : ¬ hi ≤ clock := by omega
        cases a with
        | insertionTick => simpa [actionsAt, h₁, h₂, h₃, actionClock, erased] using ih (clock+1)
        | idle => simpa [actionsAt, h₁, h₂, h₃, actionClock, erased] using ih clock
        | erase id =>
            simpa [actionsAt, h₁, h₂, h₃, actionClock, erased, Finset.insert_union] using
              congrArg (insert id) (ih clock)
      · by_cases h₂ : lo ≤ clock ∧ clock < hi
        · have h₃ : ¬ hi ≤ clock := by omega
          cases a with
          | insertionTick => simpa [actionsAt, h₁, h₂, h₃, actionClock, erased] using ih (clock+1)
          | idle => simpa [actionsAt, h₁, h₂, h₃, actionClock, erased] using ih clock
          | erase id =>
              simpa [actionsAt, h₁, h₂, h₃, actionClock, erased, Finset.union_insert,
                Finset.insert_union] using congrArg (insert id) (ih clock)
        · have h₃ : hi ≤ clock := by omega
          cases a with
          | insertionTick => simpa [actionsAt, h₁, h₂, h₃, actionClock, erased] using ih (clock+1)
          | idle => simpa [actionsAt, h₁, h₂, h₃, actionClock, erased] using ih clock
          | erase id =>
              simpa [actionsAt, h₁, h₂, h₃, actionClock, erased, Finset.union_insert] using
                congrArg (insert id) (ih clock)

private theorem phaseStart_two_le_three (b : Block) : phaseStart b 2 ≤ phaseStart b 3 :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_left (by decide : 2 ≤ 3) b.2)

private theorem queued_subset (members : Finset ℕ) (b : Block) (history : List Action) :
    queuedErasures members b history ⊆ members := by
  unfold queuedErasures
  apply (erased_actionsAt_subset _ _ _).trans
  rw [erased_blockHistory]
  exact Finset.inter_subset_left

private theorem selected_block_ready {Builder Backend : Type}
    (advance : Builder → Builder) (finished : Builder → Prop)
    (stable : ∀ s, finished s → finished (advance s)) (output : Builder → Backend)
    (erase : Backend → ℕ → Backend) (Represents : Backend → Finset ℕ → Prop)
    (execute : ∀ r live id, Represents r live → id ∈ live →
      Represents (erase r id) (live.erase id))
    (quota : ℕ) (start : Builder) (members : Finset ℕ) (b : Block)
    (history : List Action) (selected : b ∈ cover (ticks history)) (nonbase : b.1 ≠ 0)
    (fits : members.card ≤ size b.1)
    (work : ∃ w ≤ quota * size b.1, finished (advance^[w] start))
    (constructed : ∀ s, finished s → Represents (output s) members)
    (legalReplay : Valid (replayStart members b history) (replayActions members b history))
    (legalLater : Valid
      (run (replayStart members b history) (replayActions members b history))
      (directAfterReplay members b history)) :
    let built := buildDuring advance quota start (phaseActions b 1 history)
    let initialState := replayStart members b history
    let during := replayActions members b history
    let later := directAfterReplay members b history
    let replayState := run initialState during
    let replayed := replayBlock erase initialState (output built) during
    let finalState := run replayState later
    let backend := replayBlock erase replayState replayed later
    finished built ∧ replayState.pending = [] ∧ finalState.pending = [] ∧
      Invariant finalState ∧ finalState.physical = members \ erased history ∧
      Represents backend finalState.physical := by
  dsimp only
  have mature : phaseStart b 3 ≤ ticks history := cover_mature _ b selected nonbase
  have buildTicks : ticks (phaseActions b 1 history) = size b.1 := by
    rw [ticks_phaseActions, phase_finished _ _ _ ((phaseStart_two_le_three b).trans mature)]
  have replayTicks : ticks (replayActions members b history) = size b.1 := by
    rw [replayActions, ticks_phaseActions, ticks_blockHistory, phase_finished _ _ _ mature]
  have built := second_block_ready advance finished stable quota (size b.1) start
    (phaseActions b 1 history) buildTicks.ge work
  have enrolled := queued_subset members b history
  have initialInv := initial_invariant enrolled
  have reconciled := third_block_ready enrolled legalReplay (fits.trans replayTicks.ge)
  have replayInv := run_invariant initialInv legalReplay
  have finalInv := run_invariant replayInv legalLater
  have replayClear : (run (replayStart members b history) (replayActions members b history)).pending = [] :=
    reconciled.1
  have cleared : (run
      (run (replayStart members b history) (replayActions members b history))
      (directAfterReplay members b history)).pending = [] := by
    rw [pending_after, replayClear, List.drop_nil]
  have replayRep := replayBlock_represents erase Represents execute initialInv legalReplay
    (constructed _ built)
  have finalRep := replayBlock_represents erase Represents execute replayInv legalLater replayRep
  refine ⟨built, reconciled.1, cleared, finalInv, ?_, finalRep⟩
  have physical := finalInv.2.2
  simp only [replayStart] at cleared ⊢
  rw [cleared, List.toFinset_nil, Finset.sdiff_empty] at physical
  rw [← physical, reference_after, reference_after]
  have split : queuedErasures members b history ∪ erased (replayActions members b history) ∪
      erased (directAfterReplay members b history) = members ∩ erased history := by
    rw [← erased_blockHistory]
    exact erased_clock_partition _ _ _ (phaseStart_two_le_three b) _
  simp only [initial]
  ext id
  have same := Finset.ext_iff.mp split id
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at same ⊢
  tauto

end DynApproxIdx.Main.ErrataRebuild

namespace DynApproxIdx.Main.PairedStaticRectangles

open ErrataRebuild

private theorem mem_pointIDs {pts : List Point} {id i : ℕ} : i∈pointIDs pts id ↔
    ∃ p, pts[i]? = some p ∧ p.2.2=id := by
  simp only [pointIDs,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hi,h⟩
    cases hp : pts[i]? with
    | none => simp [hp] at h
    | some p => exact ⟨p,rfl,by simpa [hp] using h⟩
  · rintro ⟨p,hp,hid⟩
    exact ⟨(List.getElem?_eq_some_iff.mp hp).1,by simp [hp,hid]⟩

private theorem dels_apply (xs : List ℕ) (S : Set ℕ) :
    ((xs.map RROp.del).foldl (fun S o => o.apply S) S) = S \ {i | i∈xs} := by
  induction xs generalizing S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih]
    ext i; simp [RROp.apply,List.mem_cons]; tauto

private theorem dels_valid {xs : List ℕ} {S : Set ℕ} (hn : xs.Nodup)
    (h : ∀ i∈xs, i∈S) : RRValidFrom S (xs.map RROp.del) := by
  induction xs generalizing S with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hnx,hxs⟩ := List.nodup_cons.mp hn
    refine ⟨h x (by simp), ih hxs ?_⟩
    intro i hi
    exact ⟨h i (by simp [hi]),by intro e; apply hnx; simpa using (show i=x from e) ▸ hi⟩

private theorem deletion_correct {pts : List Point} {live : Set ℕ} {id : ℕ} (hi : id∈live) :
    RRValidFrom (livePoints pts live) ((pointIDs pts id).map RROp.del) ∧
    (((pointIDs pts id).map RROp.del).foldl (fun S o => o.apply S) (livePoints pts live)) =
      livePoints pts (live \ {id}) := by
  constructor
  · apply dels_valid (List.nodup_range.filter _)
    intro i hm
    obtain ⟨p,hp,rfl⟩ := mem_pointIDs.mp hm
    exact ⟨p,hp,hi⟩
  · rw [dels_apply]
    ext i
    constructor
    · rintro ⟨⟨p,hp,hpl⟩,hn⟩
      exact ⟨p,hp,⟨hpl,by intro e; apply hn; exact mem_pointIDs.mpr ⟨p,hp,e⟩⟩⟩
    · rintro ⟨p,hp,hpl,hn⟩
      refine ⟨⟨p,hp,hpl⟩,?_⟩
      intro hm
      obtain ⟨q,hq,hqi⟩ := mem_pointIDs.mp hm
      have hqp := Option.some.inj (hq.symm.trans hp)
      exact hn (hqp ▸ hqi)

private theorem eraseLabel_represents (pts : List Point) (present : Set ℕ) (live : Finset ℕ) (id : ℕ)
    (rep : present = livePoints pts (live : Set ℕ)) (hi : id ∈ live) :
    eraseLabel pts present id = livePoints pts ((live.erase id : Finset ℕ) : Set ℕ) := by
  rw [rep,eraseLabel,(deletion_correct (pts:=pts) (show id∈(live : Set ℕ) from hi)).2]
  congr 1
  ext j
  simp [and_comm]

private theorem valid_append {S : Set ℕ} {xs ys : List RROp} :
    RRValidFrom S (xs ++ ys) ↔
    RRValidFrom S xs ∧ RRValidFrom (xs.foldl (fun U o => o.apply U) S) ys := by
  induction xs generalizing S with
  | nil => simp [RRValidFrom]
  | cons x xs ih =>
    simp only [List.cons_append,List.foldl_cons,RRValidFrom,ih]
    tauto

private theorem point_log_valid (pts : List Point) {s : State} {as : List Action}
    (hi : Invariant s) (hv : Valid s as) :
    RRValidFrom (livePoints pts (s.physical : Set ℕ)) (pointOpLog pts s as) ∧
    ((pointOpLog pts s as).foldl (fun U o => o.apply U) (livePoints pts (s.physical : Set ℕ))) =
      livePoints pts ((run s as).physical : Set ℕ) := by
  induction as generalizing s with
  | nil => simp [pointOpLog,RRValidFrom,run]
  | cons a as ih =>
    have tail := ih (step_invariant hi a hv.1) hv.2
    have sp := step_physical s a
    cases ht : target s a with
    | none =>
      rw [ht] at sp
      simpa [pointOpLog,ht,run,sp] using tail
    | some id =>
      have hm := target_mem hi a hv.1 ht
      have hd := deletion_correct (pts:=pts) (show id∈(s.physical : Set ℕ) from hm)
      have eq := eraseLabel_represents pts (livePoints pts (s.physical : Set ℕ)) s.physical id rfl hm
      rw [ht] at sp
      have he : ((pointIDs pts id).map RROp.del).foldl (fun S o => o.apply S)
          (livePoints pts (s.physical : Set ℕ)) =
        livePoints pts ((step s a).physical : Set ℕ) := by
        simpa [eraseLabel,sp] using eq
      simp only [pointOpLog,ht,Option.elim,valid_append,List.foldl_append,he,run]
      exact ⟨⟨hd.1, tail.1⟩,tail.2⟩

end DynApproxIdx.Main.PairedStaticRectangles

open DynApproxIdx.Main
open DynApproxIdx.Main.ErrataRebuild
open DynApproxIdx.Main.DelayedDyadicCover
open DynApproxIdx.Main.PairedStaticRectangles

theorem solution {Builder : Type}
    (advance : Builder → Builder) (finished : Builder → Prop)
    (stable : ∀ s, finished s → finished (advance s)) (output : Builder → Set ℕ)
    (quota : ℕ) (start : Builder) (members : Finset ℕ) (b : Block)
    (left right : Ranks) (history : List Action)
    (chosen : b ∈ cover (ticks history)) (positiveLevel : b.1 ≠ 0)
    (fits : members.card ≤ size b.1)
    (work : ∃ w ≤ quota * size b.1, finished (advance^[w] start))
    (constructed : ∀ s, finished s →
      output s = livePoints (points members.toList left right) (members : Set ℕ))
    (legalReplay : Valid (replayStart members b history) (replayActions members b history))
    (legalLater : Valid
      (run (replayStart members b history) (replayActions members b history))
      (directAfterReplay members b history)) :
    let pts := points members.toList left right
    let built := buildDuring advance quota start (phaseActions b 1 history)
    let initialState := replayStart members b history
    let during := replayActions members b history
    let later := directAfterReplay members b history
    let reconciled := run initialState during
    let finalState := run reconciled later
    let ops := pointOpLog pts initialState during ++ pointOpLog pts reconciled later
    finished built ∧ reconciled.pending = [] ∧ finalState.pending = [] ∧
      finalState.physical = members \ erased history ∧
      RRValidFrom (output built) ops ∧
      ops.foldl (fun S o => o.apply S) (output built) =
        livePoints pts ((members \ erased history : Finset ℕ) : Set ℕ) := by
  dsimp only
  let pts := points members.toList left right
  obtain ⟨built, cleared, finalCleared, _, physical, _⟩ :=
    selected_block_ready advance finished stable output (eraseLabel pts)
      (fun (present : Set ℕ) live => present = livePoints pts (live : Set ℕ))
      (eraseLabel_represents pts) quota start members b history chosen positiveLevel fits work
      constructed legalReplay legalLater
  have initialInv : Invariant (replayStart members b history) :=
    initial_invariant (queued_subset members b history)
  have duringSpec := point_log_valid pts initialInv legalReplay
  have laterSpec := point_log_valid pts (run_invariant initialInv legalReplay) legalLater
  refine ⟨built, cleared, finalCleared, physical, ?_, ?_⟩
  · rw [constructed _ built]
    apply valid_append.mpr
    exact ⟨duringSpec.1, duringSpec.2 ▸ laterSpec.1⟩
  · rw [constructed _ built, List.foldl_append]
    exact duringSpec.2 ▸ laterSpec.2.trans
      (congrArg (fun ids : Finset ℕ => livePoints pts (ids : Set ℕ)) physical)
