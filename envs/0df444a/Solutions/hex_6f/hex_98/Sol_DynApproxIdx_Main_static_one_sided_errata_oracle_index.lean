-- Prove2me | solution 1 for DynApproxIdx.Main.static_one_sided_errata_oracle_index
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:47:13.303773+00:00
-- url     : https://prove2.me/submissions/4d6f9a44-da64-4369-8449-69e0acdb2c1c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_bd.hex_e3.Def_DynApproxIdx_Main_StaticErrataLayer
import Theorems.hex_fc.hex_09.Thm_DynApproxIdx_Main_greedy_prefix_edit_search
import Theorems.hex_51.hex_ea.Thm_DynApproxIdx_Main_errata_greedy_divergence_dispatch
import Theorems.hex_01.hex_80.Thm_DynApproxIdx_Main_static_errata_bucket_route_partition
import Theorems.hex_f2.hex_d1.Thm_DynApproxIdx_Main_static_errata_layer_oracle_program

namespace Hamming

open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.HammingDispatch
open DynApproxIdx.Main PMEdits.Main HammingSumset729.Approximation

private theorem cons_same (k a : ℕ) (p s : Word) :
    hits k (a::p) (a::s) = hits k p s := by
  cases k <;> simp [hits]

private theorem tied_eq (k : ℕ) (p s : Word) : tiedHits k p s = hits (k+1) p s := by
  cases p <;> cases s <;> rw [hits] <;> rfl

private theorem corrected_cons_same (a : ℕ) (r s : Word) :
    corrected (a::r) (a::s) = (corrected r s).map (List.cons a) := by
  simp [corrected, lcp, Nat.add_comm 1]
  cases r.drop (lcp r s) <;> cases s.drop (lcp r s) <;> rfl

private theorem route_correct (k : ℕ) (r p s : Word) :
    route k r p s = hits (k+1) p s := by
  induction r generalizing p s with
  | nil => simp [route, lcp, tied_eq]
  | cons b r ih =>
    cases p with
    | nil =>
      cases s with
      | nil => simp [route, lcp, tied_eq]
      | cons y s =>
        by_cases h : b = y
        · simp [route, lcp, h, hits, Nat.add_comm 1]
        · simp [route, lcp, h, tied_eq]
    | cons x p =>
      cases s with
      | nil =>
        by_cases h : b = x
        · subst x
          simp [route, lcp, corrected, hits, Nat.add_comm 1]
        · simp [route, lcp, h, tied_eq]
      | cons y s =>
        by_cases hp : b = x
        · subst x
          by_cases hs : b = y
          · subst y
            rw [cons_same, ← ih]
            simp [route, corrected_cons_same, lcp, Nat.add_comm 1, Function.comp_def, cons_same]
          · rw [hits, if_neg hs]
            simp [route, lcp, hs, corrected, cons_same, Nat.add_comm 1]
        · by_cases hs : b = y
          · subst y
            rw [hits, if_neg (Ne.symm hp)]
            simp [route, lcp, hp, corrected, cons_same, Nat.add_comm 1]
          · simp [route, lcp, hp, hs, tied_eq]

private theorem hits_spec (k : ℕ) (p s : Word) :
    (0 < hits k p s ↔ 0 ∈ OccH k p s) ∧ hits k p s ≤ 1 := by
  simp only [OccH, Set.mem_ofPred_eq, Nat.zero_add, frag, List.drop_zero, Nat.sub_zero]
  induction p generalizing k s with
  | nil => simp [hits, distance]
  | cons x p ih =>
    cases s with
    | nil => simp [hits]
    | cons y s =>
      by_cases h : x = y
      · subst y
        simpa [cons_same, distance] using ih k s
      · cases k with
        | zero => simp [hits, h, distance]
        | succ k => simpa [hits, h, distance] using ih k s

theorem hamming_result (k : ℕ) (reference pattern text : Word) :
    route k reference pattern text = hits (k+1) pattern text ∧
    (0 < route k reference pattern text ↔ 0 ∈ OccH (k+1) pattern text) ∧
    route k reference pattern text ≤ 1 := by
  rw [route_correct]
  exact ⟨rfl, hits_spec _ _ _⟩

end Hamming
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles PairedResources GreedyPrefix

/-- Exact statement of the mission's edit-search lemma as an explicit input. -/
def GreedyLaw : Prop := ∀ (k : ℕ) (p s : List ℕ),
    (0 < reports k p s ↔ ∃ t ≤ s.length, PMEdits.Main.ed p (s.take t) ≤ k) ∧
    reports k p s ≤ 3^k ∧ 2*calls k p s + 1 ≤ 3^(k+1)

theorem branches_spec (greedy : GreedyLaw) (edit : Bool) (k : ℕ) (r p s : Word) :
    (0 < branches edit r p s k ↔ prefixMatches edit k p s) ∧
    branches edit r p s k ≤ duplicates edit k := by
  cases edit with
  | false =>
    cases k with
    | zero => exact Hamming.hits_spec 0 p s
    | succ k => exact (Hamming.hamming_result k r p s).2
  | true =>
    have eq : branches true r p s k = reports k p s := by
      cases k with
      | zero => rfl
      | succ k => exact errata_greedy_divergence_dispatch k r p s
    rw [eq]
    refine ⟨?_, (greedy k p s).2.1⟩
    simpa [prefixMatches, PMEdits.Main.Occ, PMEdits.Main.frag] using (greedy k p s).1

private theorem missing (f : ℕ → ℕ) (id : ℕ) (db : Dictionary)
    (h : id ∉ db.map Prod.fst) : countRows f id db = 0 := by
  induction db with
  | nil => rfl
  | cons a db ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hz := ih h.2
    simp [countRows] at hz
    simp [countRows, Ne.symm h.1, hz]

private theorem countRows_spec (f : ℕ → ℕ) (id limit : ℕ) (db : Dictionary)
    (h : (db.map Prod.fst).Nodup) (hb : ∀ i, f i ≤ limit) :
    (0 < countRows f id db ↔ ∃ i, (id,i) ∈ db ∧ 0 < f i) ∧ countRows f id db ≤ limit := by
  induction db with
  | nil => simp [countRows]
  | cons a db ih =>
    obtain ⟨j,i⟩ := a
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : j = id
    · subst j
      have hz := missing f id db h.1
      have hn : ∀ t, (id,t) ∉ db := fun t ht => h.1 (List.mem_map_of_mem ht)
      simp [countRows] at hz
      simp [countRows, hz, hn, hb]
    · simpa [countRows, Ne.symm he, he] using ih h.2

/-- Reduces both metrics' complete semantic and multiplicity postcondition to
the routing identity on terminal ranks. References may vary per query. -/
theorem answer_of_counts (greedy : GreedyLaw) (edit : Bool) (k : ℕ) (r p : Word)
    (corpus : Corpus) (db : Dictionary) (labels : List ℕ) (ranges : List Interval)
    (unique : (db.map Prod.fst).Nodup)
    (valid : ∀ q ∈ ranges, q.1 ≤ q.2 ∧ q.2 < labels.length)
    (counts : ∀ id, (selected ranges (terminalRanks labels id)).length =
      countRows (fun i => branches edit r p (wordAt corpus i) k) id db) :
    Answer edit k p corpus db labels ranges := by
  have hc := fun id => countRows_spec (fun i => branches edit r p (wordAt corpus i) k)
    id (duplicates edit k) db unique (fun i => (branches_spec greedy edit k r p _).2)
  refine ⟨valid, ?_, fun id => (counts id).trans_le (hc id).2⟩
  intro id
  unfold sideHit
  have pos : ∀ xs : List ℕ, (∃ x, x ∈ xs) ↔ 0 < xs.length := by
    intro xs
    cases xs <;> simp
  rw [pos, counts, (hc id).1]
  simp only [branches_spec greedy]

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence ErrataBuckets GreedyPrefix PairedStaticRectangles

def BucketLaw : Prop := ∀ (tag : Entry → ℕ) (db : List Entry) (key : ℕ),
    let bs := bins tag db
    let g := ErrataBuckets.splitAt bs key
    let payload := fun parts : List GroupRouting.Piece => parts.flatMap fun part =>
      grouped bs (GroupRouting.members part)
    let equal := g.equal.toList.flatMap fun item => contentsOf bs item.1
    (payload g.lower).Perm (db.filter fun entry => decide (tag entry < key)) ∧
    equal.Perm (db.filter fun entry => decide (tag entry = key)) ∧
    (payload g.upper).Perm (db.filter fun entry => decide (key < tag entry)) ∧
    g.steps ≤ Nat.log 2 db.length+1 ∧ g.lower.length+g.upper.length ≤ 2*g.steps

private theorem perm_tally {a b : List Entry} (h : a.Perm b) (id : ℕ) (f : Word → ℕ) :
    tally id f a = tally id f b := by
  unfold tally
  exact (h.map _).sum_eq

private theorem combine (edit : Bool) (k : ℕ) (r p : Word) (id : ℕ) (xs : List Entry) :
    tally id (beforeQuery edit k r p) (xs.filter fun e => decide (lcp r e.2 < lcp r p)) +
    tally id (atQuery edit k r p) (xs.filter fun e => decide (lcp r e.2 = lcp r p)) +
    tally id (afterQuery edit k r p) (xs.filter fun e => decide (lcp r p < lcp r e.2)) =
    tally id (fun s => branches edit r p s (k+1)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,s⟩ := a
    have single : (if lcp r s < lcp r p then beforeQuery edit k r p s else
        if lcp r s = lcp r p then atQuery edit k r p s else afterQuery edit k r p s) =
        branches edit r p s (k+1) := by
      rcases lt_trichotomy (lcp r s) (lcp r p) with h|h|h
      · cases edit <;> simp [branches, beforeQuery, dispatch, HammingDispatch.route, h]
      · cases edit <;> simp [branches, atQuery, dispatch, HammingDispatch.route, h]
      · cases edit <;> simp [branches, afterQuery, dispatch, HammingDispatch.route, h,
          Nat.not_lt_of_ge h.le, Ne.symm (Nat.ne_of_lt h)]
    simp only [tally] at ih
    rcases lt_trichotomy (lcp r s) (lcp r p) with h|h|h
    · simp [tally, h, Nat.not_lt_of_ge h.le, Nat.ne_of_lt h] at single ⊢
      rw [single]
      omega
    · simp [tally, h] at single ⊢
      rw [single]
      omega
    · simp [tally, h, Nat.not_lt_of_ge h.le, Ne.symm (Nat.ne_of_lt h)] at single ⊢
      rw [single]
      omega

theorem layer_count (buckets : BucketLaw) (edit : Bool) (k : ℕ) (r p : Word)
    (corpus : Corpus) (db : Dictionary) (id : ℕ) :
    layer edit k r p (catalog r corpus db) id =
      countRows (fun i => branches edit r p (wordAt corpus i) (k+1)) id db := by
  obtain ⟨hl,he,hu,_⟩ := buckets (fun e => lcp r e.2) (entries corpus db) (lcp r p)
  unfold layer catalog
  dsimp only
  rw [perm_tally hl, perm_tally he, perm_tally hu, combine]
  simp [tally, entries, countRows, Function.comp_def]

theorem answer_of_layer (buckets : BucketLaw) (greedy : GreedyLaw)
    (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary)
    (labels : List ℕ) (ranges : List Interval) (unique : (db.map Prod.fst).Nodup)
    (valid : ∀ q ∈ ranges, q.1 ≤ q.2 ∧ q.2 < labels.length)
    (realized : ∀ id, (selected ranges (terminalRanks labels id)).length =
      layer edit k r p (catalog r corpus db) id) :
    Answer edit (k+1) p corpus db labels ranges ∧
    let g := ErrataBuckets.splitAt (catalog r corpus db) (lcp r p)
    g.steps ≤ Nat.log 2 db.length + 1 ∧ g.lower.length + g.upper.length ≤ 2*g.steps := by
  refine ⟨answer_of_counts greedy edit (k+1) r p corpus db labels ranges unique valid
    (fun id => (realized id).trans (layer_count buckets edit k r p corpus db id)), ?_⟩
  simpa only [catalog, entries, List.length_map] using
    (buckets (fun e => lcp r e.2) (entries corpus db) (lcp r p)).2.2.2

end DynApproxIdx.Main.StaticErrataOracleIndex
namespace DynApproxIdx.Main.StaticErrataOracleIndex
open ErrataDivergence PairedStaticRectangles
theorem realizes_of_layer (buckets : BucketLaw) (greedy : GreedyLaw)
    (P : OracleProgram) (c A : ℝ) (e d : ℕ) (build : LayerProgram P c A e d) :
    Realizes P c A e d := by
  obtain ⟨hc,hA,hd,b⟩ := build
  refine ⟨hc,hA,hd,?_⟩
  intro N alphabet k edit corpus db hN hk hv w hw
  obtain ⟨t,ht,htime,hspace,hout,hlabels,hranks,r,q⟩ :=
    b N alphabet k edit corpus db hN hk hv w hw
  refine ⟨t,ht,htime,hspace,hout,hlabels,hranks,?_⟩
  intro h hh x pc inp mem
  obtain ⟨u,ranges,hu,hcost,hcount,hcells,hpc,ho,hm,endpoints,observed⟩ :=
    q h hh x pc inp mem
  refine ⟨u,ranges,hu,hcost,hcount,hcells,hpc,ho,hm,?_⟩
  have unique := hv.2.2.2.2.1
  cases k with
  | zero =>
    exact answer_of_counts greedy edit 0 r _ corpus db _ _ unique endpoints observed
  | succ k =>
    exact (answer_of_layer buckets greedy edit k r _ corpus db _ _ unique endpoints observed).1

end DynApproxIdx.Main.StaticErrataOracleIndex

theorem solution :
    ∃ (P : DynApproxIdx.Main.StaticErrataOracleIndex.OracleProgram) (c A : ℝ) (e d : ℕ),
      DynApproxIdx.Main.StaticErrataOracleIndex.Realizes P c A e d := by
  obtain ⟨P,c,A,e,d,h⟩ := DynApproxIdx.Main.static_errata_layer_oracle_program
  exact ⟨P,c,A,e,d,DynApproxIdx.Main.StaticErrataOracleIndex.realizes_of_layer
    DynApproxIdx.Main.static_errata_bucket_route_partition DynApproxIdx.Main.greedy_prefix_edit_search
    P c A e d h⟩
