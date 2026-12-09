-- Prove2me | solution 1 for AdaptiveRefresh.Main.refresh_count_transcript_cover
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-09T20:42:28.274848+00:00
-- url     : https://prove2.me/submissions/71f8b57f-509c-495c-8608-9bea47ae2aa7

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Theorems.hex_55.hex_e9.Thm_AdaptiveRefresh_Main_counter_repairs

namespace AdaptiveRefresh.Main

noncomputable def centeredTapeBit (p : ℝ) (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if ω i < p then 1 - p else 0 - p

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
open RefreshReplay

private theorem sampledWeight_as_tag_sum (p : ℝ) (ω : ℕ → ℝ) (v : ℕ)
    (tags : List (Edge × ℕ)) :
    ((incident ((tags.filter (fun e => ω e.2 < p)).map
      (fun e => {e.1 with weight := p⁻¹})) v).map Edge.weight).sum =
      ((tags.filter (fun e => onVertex v e.1)).map
        (fun e => if ω e.2 < p then p⁻¹ else 0)).sum := by
  classical
  induction tags with
  | nil => rfl
  | cons e es ih =>
    simp [incident, onVertex] at ih
    rcases e with ⟨e, i⟩
    by_cases h : ω i < p <;> by_cases hu : e.u = v <;> by_cases hv : e.v = v <;>
      simp [incident, onVertex, h, hu, hv, ih]

private theorem list_ones {G : Graph} (h : ∀ e ∈ G, e.weight = 1) :
    (G.map Edge.weight).sum = (G.length : ℝ) := by
  induction G with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h e (by simp), ih (fun f hf => h f (by simp [hf])), add_comm]

/-- A violated degree test at a replay boundary is exactly the corresponding
centered Bernoulli test on the sampled incident coordinates. -/
theorem RefreshReplay.degreeTest_matches {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (q : RefreshReplay) (v : Fin n)
    (hv : v.val = vertex G op) (p : ℝ) (ω : ℕ → ℝ) (hp : 0 < p)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hLive : q.live.Sublist G) (hPerm : (q.tags.map Prod.fst).Perm q.live)
    (huniq : (q.tags.map Prod.snd).Nodup) :
    p * (degree n (sparsifier p ω q) v - degree n q.live v) =
      ∑ i ∈ degreeBlock G op q, centeredTapeBit p i ω := by
  classical
  let A := degreeBlock G op q
  let tags := q.tags.filter (fun e => onVertex (vertex G op) e.1)
  have hende (e : Edge) (he : e ∈ G) : e.u < n ∧ e.v < n ∧ e.u ≠ e.v := by
    obtain ⟨hu, hv, hne, _⟩ := hG.2 e he
    exact ⟨hu, hv, hne⟩
  have hLiveDegree : degree n q.live v = (A.card : ℝ) := by
    rw [degree_eq_incident_weight n _ (fun e he => hende e (hLive.subset he)), list_ones]
    · rw [degreeBlock_card G op q hPerm huniq, hv]
    · intro e he
      exact hw e (hLive.subset (List.mem_filter.mp he).1)
  have hHvalid (e : Edge) (he : e ∈ sparsifier p ω q) :
      e.u < n ∧ e.v < n ∧ e.u ≠ e.v := by
    rw [sparsifier] at he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    apply hende f.1
    exact hLive.subset (hPerm.mem_iff.mp (List.mem_map.mpr ⟨f, (List.mem_filter.mp hf).1, rfl⟩))
  have hHdegree : degree n (sparsifier p ω q) v =
      ∑ i ∈ A, if ω i < p then p⁻¹ else 0 := by
    rw [degree_eq_incident_weight n _ hHvalid, hv]
    change ((incident ((q.tags.filter (fun e => ω e.2 < p)).map
      (fun e => {e.1 with weight := p⁻¹})) (vertex G op)).map Edge.weight).sum = _
    rw [sampledWeight_as_tag_sum]
    change (tags.map (fun e => if ω e.2 < p then p⁻¹ else 0)).sum = _
    have hN : (tags.map Prod.snd).Nodup :=
      huniq.sublist (List.filter_sublist.map _)
    change _ = ∑ i ∈ (tags.map Prod.snd).toFinset, if ω i < p then p⁻¹ else 0
    rw [List.sum_toFinset _ hN, List.map_map]
    rfl
  change p * (degree n (sparsifier p ω q) v - degree n q.live v) =
      ∑ i ∈ A, centeredTapeBit p i ω
  rw [hLiveDegree, hHdegree, mul_sub, Finset.mul_sum]
  have hsum : (∑ _i ∈ A, p) = p * (A.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω i < p <;> simp [centeredTapeBit, h, mul_inv_cancel₀ hp.ne']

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
open RefreshReplay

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

/-- A real execution follows each recorded operation of the fixed transcript. -/
inductive RealizedRefreshes (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    RefreshReplay → List (RefreshTranscriptOp n G.length) → RefreshReplay → Prop where
  | nil (q : RefreshReplay) : RealizedRefreshes n G η t S ω q [] q
  | cons {q last : RefreshReplay} {op : RefreshTranscriptOp n G.length} {ops}
      (recorded : RecordedRefresh G η (refreshRun n G η t false S ω q.next)
        (refreshRun n G η t false S ω (q.next + 1)) op)
      (tail : RealizedRefreshes n G η t S ω (step G op q) ops last) :
      RealizedRefreshes n G η t S ω q (op :: ops) last

theorem exists_realizedRefreshes (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (j r : ℕ) (q : RefreshReplay)
    (ha : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next))
    (hr : (refreshRun n G η t false S ω q.next).refreshes + r ≤
      (refreshRun n G η t false S ω j).refreshes) :
    ∃ ops last, ops.length = r ∧ RealizedRefreshes n G η t S ω q ops last := by
  induction r generalizing q with
  | zero => exact ⟨[], q, rfl, .nil q⟩
  | succ r ih =>
    let s := refreshRun n G η t false S ω q.next
    have hj : q.next + 1 ≤ j := by
      by_contra h
      have hle : j ≤ q.next := by omega
      have hMono : (refreshRun n G η t false S ω j).refreshes ≤
          (refreshRun n G η t false S ω q.next).refreshes :=
        refreshRun_refreshes_monotone n G η t S ω hle
      omega
    have hsub := (refreshRun_live_deletion_bounds n G η t S ω q.next).1
    have hrec := refreshStep_recorded G η t S ω q.next s ha.stopped ha.pending hsub
    change (refreshRun n G η t false S ω (q.next + 1) = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s (refreshRun n G η t false S ω (q.next + 1)) op ∧
        (refreshOpDeletes op = 1 → s.deletions < t) at hrec
    rcases hrec with hstop | ⟨op, hRec, _⟩
    · have hst : (refreshRun n G η t false S ω (q.next + 1)).stopped = true := by rw [hstop]
      have he := refreshRun_eq_of_stopped n G η t S ω _ _ hj hst
      rw [hstop] at he
      have hk := congrArg RefreshState.refreshes he
      change (refreshRun n G η t false S ω j).refreshes = s.refreshes at hk
      change s.refreshes + (r + 1) ≤ _ at hr
      omega
    · obtain ⟨hAgree, hNext, _, _⟩ := replayAgrees_step n G η t S ω q op ha hRec
      have hk : (refreshRun n G η t false S ω (step G op q).next).refreshes + r ≤
          (refreshRun n G η t false S ω j).refreshes := by rw [hNext]; omega
      obtain ⟨ops, last, hlen, ht⟩ := ih (step G op q) hAgree hk
      exact ⟨op :: ops, last, by simp [hlen], .cons hRec ht⟩

/-- Replaying all realized operations accounts for every refresh, classified by kind. -/
theorem RealizedRefreshes.counts {n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes n G η t S ω q ops last)
    (ha : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next)) :
    let a := refreshRun n G η t false S ω q.next
    let b := refreshRun n G η t false S ω last.next
    b.refreshes = a.refreshes + ops.length ∧
    b.deletions + b.counterRepairs + (degreeBlocks G ops q).length =
      a.deletions + a.counterRepairs + ops.length := by
  induction h with
  | nil q => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    obtain ⟨ha', hr, hd, hc⟩ := replayAgrees_step n G η t S ω q op ha hRec
    have hh := ih ha'
    dsimp only at hh ⊢
    rcases hh with ⟨hR, hKinds⟩
    constructor
    · simp only [List.length_cons]
      omega
    · rw [hd, hc] at hKinds
      simp only [List.length_cons, degreeBlocks]
      cases op with
      | inl k => simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢; omega
      | inr pair =>
        rcases pair with ⟨v, b⟩
        cases b <;> simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢ <;> omega

end AdaptiveRefresh.Main

open scoped BigOperators

namespace AdaptiveRefresh.Main
open RefreshReplay

theorem RefreshReplay.bounded_degreeBlocks {n : ℕ} (G : Graph) (ops : List (RefreshTranscriptOp n G.length))
    (q : RefreshReplay) (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hsub : q.live.Sublist G) (hperm : (q.tags.map Prod.fst).Perm q.live)
    (hu : (q.tags.map Prod.snd).Nodup) (hread : ∀ i ∈ q.coordinates, i < q.next) :
    ∀ A ∈ degreeBlocks G ops q, (A.card : ℝ) ≤ initialMaxDegree n G := by
  induction ops generalizing q with
  | nil => simp [degreeBlocks]
  | cons op ops ih =>
    have hnext := ih (step G op q) (step_live_sublist G op q hsub)
      (step_tags_perm_of_valid G op q hG hsub hperm)
      (step_tags_nodup G op q hread hu) (step_coordinates_lt G op q hread)
    rw [degreeBlocks]
    split
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | h
      · cases op with
        | inl k => simp [isDegree] at *
        | inr pair =>
          rcases pair with ⟨v, flag⟩
          rw [degreeBlock_card G (.inr (v, flag)) q hperm hu]
          change ((incident q.live v.val).length : ℝ) ≤ _
          have hm (e : Edge) (he : e ∈ q.live) :
              e.u < n ∧ e.v < n ∧ e.u ≠ e.v := by
            obtain ⟨h₁, h₂, h₃, _⟩ := hG.2 e (hsub.subset he)
            exact ⟨h₁, h₂, h₃⟩
          have hdeg := degree_eq_incident_weight n q.live hm v
          have hsum (L : Graph) (hL : L.Sublist G) : (L.map Edge.weight).sum = (L.length : ℝ) := by
            induction L with
            | nil => simp
            | cons e es ih =>
              have he := hw e (hL.subset (by simp))
              have hr := ih ((List.sublist_cons_self _ _).trans hL)
              simp [he, hr, add_comm]
          rw [hsum (incident q.live v.val) (List.filter_sublist.trans hsub)] at hdeg
          rw [← hdeg]
          exact degree_of_live_supported_le_initial n G q.live v hG hw hsub
      · exact hnext A h
    · exact hnext

/-- Every degree block of a realized transcript witnesses a genuine failed test. -/
theorem RealizedRefreshes.degreeTests {n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes n G η t S ω q ops last)
    (hctx : SamplingContext n G η)
    (ha : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next))
    (hsub : q.live.Sublist G) (hperm : (q.tags.map Prod.fst).Perm q.live)
    (hu : (q.tags.map Prod.snd).Nodup) (hread : ∀ i ∈ q.coordinates, i < q.next) :
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ G.length
    ∀ A ∈ degreeBlocks G ops q, η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω| := by
  induction h with
  | nil => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ G.length
    have hp : 0 < p := hctx.2.2.2.2.2.2.2.1
    have hnext := (replayAgrees_step n G η t S ω q op ha hRec).1
    have htail := ih hnext (step_live_sublist G op q hsub)
      (step_tags_perm_of_valid G op q hctx.1 hsub hperm)
      (step_tags_nodup G op q hread hu) (step_coordinates_lt G op q hread)
    dsimp only at htail ⊢
    rw [degreeBlocks]
    split
    next hDegree =>
      intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · cases op with
        | inl k => simp [isDegree] at hDegree
        | inr pair =>
          rcases pair with ⟨v, flag⟩
          let op : RefreshTranscriptOp n G.length := .inr (v, flag)
          have h₁ := hRec.degreeTest v hDegree rfl
          rw [ha.sparsifier, ha.live] at h₁
          have he := degreeTest_matches G op q v rfl p ω hp hctx.1 hctx.2.1 hsub hperm hu
          change η * p * Δ / 2 < |∑ i ∈ degreeBlock G op q, centeredTapeBit p i ω|
          rw [← he, abs_mul, abs_of_pos hp]
          have hh := mul_lt_mul_of_pos_left h₁ hp
          calc
            η * p * Δ / 2 = p * (η * Δ / 2) := by ring
            _ < _ := hh
      · exact htail A hA
    · exact htail

end AdaptiveRefresh.Main

open scoped BigOperators
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RefreshReplay

private theorem context_edgeCount_ge_five {n : ℕ} {G : Graph} {η : ℝ}
    (hctx : SamplingContext n G η) : 5 ≤ G.length := by
  let m := G.length
  let Δ := initialMaxDegree n G
  let p := samplingRate η Δ m
  have hη : 0 < η := hctx.2.2.2.2.1
  have hη1 : η < 1 / 2 := hctx.2.2.2.2.2.1
  have hΔ : 0 < Δ := hctx.2.2.2.2.2.2.1
  have hp : 0 < p := hctx.2.2.2.2.2.2.2.1
  have hp1 : p < 1 := hctx.2.2.2.2.2.2.2.2
  have hDelta : Δ ≤ (m : ℝ) := initialMaxDegree_le_edgeCount n G hctx.1 hctx.2.1
  have hm : 2 ≤ m := by
    have hmLog : Real.log (m : ℝ) ≠ 0 := by
      intro h
      simp [p, samplingRate, h] at hp
    by_contra h
    have hm1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
    · simp [h0] at hmLog
    · simp [h1] at hmLog
  have hRate : η ^ 2 * p * Δ = 10000 * Real.log (m : ℝ) ^ 2 := by
    have raw : 10 ^ 4 * Δ⁻¹ * η⁻¹ ^ 2 * Real.log (m : ℝ) ^ 2 < 1 := by
      simpa [p, samplingRate] using hp1
    dsimp only [p, samplingRate]
    rw [min_eq_right raw.le]
    field_simp [hη.ne', hΔ.ne'] <;> ring
  have he : η ^ 2 ≤ 1 := by nlinarith
  have hleft : η ^ 2 * p * Δ ≤ (m : ℝ) := by
    calc
      _ ≤ 1 * 1 * Δ := by gcongr
      _ = Δ := by ring
      _ ≤ _ := hDelta
  have hlog : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := by
    refine le_trans (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2) ?_
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hbig : (2500 : ℝ) ≤ m := by
    have hs : (1 / 2 : ℝ) ^ 2 ≤ Real.log (m : ℝ) ^ 2 := by gcongr <;> norm_num
    rw [hRate] at hleft
    linarith
  exact_mod_cast (show (5 : ℝ) ≤ m by linarith)

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) :
    let m := G.length
    let r := 2 * t + 3
    let b := r - t - r / 8
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ m
    ∃ candidates : Finset (List (Finset ℕ)),
      candidates.card ≤ m ^ (2 * r) ∧
      (∀ blocks ∈ candidates, b ≤ blocks.length ∧ blocks.Pairwise Disjoint ∧
        ∀ A ∈ blocks, (A.card : ℝ) ≤ Δ) ∧
      ∀ (ω : ℕ → ℝ), (∃ i, r ≤ (refreshRun n G η t false S ω i).refreshes) →
        ∃ blocks ∈ candidates, ∀ A ∈ blocks,
          η * p * Δ / 2 < |∑ j ∈ A, if ω j < p then 1 - p else 0 - p| := by
  classical
  let m := G.length
  let r := 2 * t + 3
  let b := r - t - r / 8
  let q := initial G
  let encode (f : Fin r → RefreshTranscriptOp n m) := degreeBlocks G (List.ofFn f) q
  let candidates := (Finset.univ.image encode).filter (fun blocks => b ≤ blocks.length)
  have hperm : (q.tags.map Prod.fst).Perm q.live := by simp [q, initial, List.zipIdx_map_fst]
  have hu : (q.tags.map Prod.snd).Nodup := List.nodup_zipIdx_map_snd G
  have hread := initial_coordinates_lt G
  refine ⟨candidates, ?_, ?_, ?_⟩
  · calc
      candidates.card ≤ (Finset.univ.image encode).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin r → RefreshTranscriptOp n m)).card := Finset.card_image_le
      _ = Fintype.card (Fin r → RefreshTranscriptOp n m) := Finset.card_univ
      _ ≤ m ^ (2 * r) := fixedTranscript_count n m r (vertexCount_le_twice_edgeCount n G η hctx)
        (context_edgeCount_ge_five hctx)
  · intro blocks h
    change blocks ∈ candidates at h
    obtain ⟨himg, hlen⟩ := Finset.mem_filter.mp h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨hlen, initial_pairwise_degreeBlocks G (List.ofFn f),
      bounded_degreeBlocks G (List.ofFn f) q hctx.1 hctx.2.1 (List.Sublist.refl G) hperm hu hread⟩
  · intro ω hBad
    obtain ⟨j, hj⟩ := hBad
    have ha := replayAgrees_initial n G η t S ω
    have hflush := refreshRun_flushPending n G η t false S ω 0 G rfl rfl
    let a := refreshRun n G η t false S ω q.next
    have hR0 : a.refreshes = 0 := by simpa [a, q, initial, refreshRun] using hflush.refreshes
    have hD0 : a.deletions = 0 := by simpa [a, q, initial, refreshRun] using hflush.deletions
    have hC0 : a.counterRepairs = 0 := by simpa [a, q, initial, refreshRun] using hflush.counterRepairs
    have hr : a.refreshes + r ≤ (refreshRun n G η t false S ω j).refreshes := by
      rw [hR0, zero_add]; exact hj
    obtain ⟨ops, last, hlen, ht⟩ := exists_realizedRefreshes n G η t S ω j r q ha hr
    let z := refreshRun n G η t false S ω last.next
    obtain ⟨hR, hKinds⟩ := ht.counts ha
    change z.refreshes = a.refreshes + ops.length at hR
    change z.deletions + z.counterRepairs + (degreeBlocks G ops q).length =
      a.deletions + a.counterRepairs + ops.length at hKinds
    rw [hR0, hlen, zero_add] at hR
    rw [hD0, hC0, hlen, zero_add, zero_add] at hKinds
    have hdel : z.deletions ≤ t := (refreshRun_live_deletion_bounds n G η t S ω last.next).2
    have hcounter : 8 * z.counterRepairs ≤ r := by
      have h := counter_repairs n G η t hctx S ω last.next
      change 8 * (z.counterRepairs : ℝ) ≤ (z.refreshes : ℝ) at h
      rw [hR] at h
      exact_mod_cast h
    have hN : b ≤ (degreeBlocks G ops q).length := by dsimp [b]; omega
    let f (i : Fin r) : RefreshTranscriptOp n m := ops[i.val]'(by omega)
    have hf : List.ofFn f = ops := by
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simp only [List.getElem_ofFn, f]
    refine ⟨degreeBlocks G ops q, ?_, ?_⟩
    · change degreeBlocks G ops q ∈ candidates
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩, hN⟩
      change degreeBlocks G (List.ofFn f) q = degreeBlocks G ops q
      rw [hf]
    · have h := ht.degreeTests hctx ha (List.Sublist.refl G) hperm hu hread
      simpa only [centeredTapeBit] using h
