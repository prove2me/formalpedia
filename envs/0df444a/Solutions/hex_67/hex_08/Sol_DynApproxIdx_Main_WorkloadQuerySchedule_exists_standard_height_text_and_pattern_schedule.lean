-- Prove2me | solution 1 for DynApproxIdx.Main.WorkloadQuerySchedule.exists_standard_height_text_and_pattern_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T01:46:56.569484+00:00
-- url     : https://prove2.me/submissions/8338814c-c2a2-4398-80fe-391bbb24b882

import Definitions.hex_05.hex_89.Def_DynApproxIdx_Main_QuerySchedule_PassPrefix
import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Definitions.hex_c3.hex_06.Def_DynApproxIdx_Main_NativeParseInfo
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Definitions.hex_a0.hex_15.Def_DynApproxIdx_Main_IndexedQueryData_PreparedTextIndex
import Theorems.hex_59.hex_b3.Thm_DynApproxIdx_Main_fixed_workload_parse_depth
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Mathlib.Util.PrintSorries

/-!
Standalone D03 package: one standard-height schedule for text windows and
query patterns, plus fully inhabited published semantic PreparedTextIndex
certificates.  Abstract trees are not claimed to be native stored trees.
-/
/-!
# One standard-height schedule for text windows and query patterns

This is the D03 strengthening of Wave 13's text-only schedule.  The two
imported facts are Proved on the platform (UUIDs in their source headers).
All extraction, schedule, and arithmetic declarations here are proved.
-/

namespace DynApproxIdx.Main.WorkloadQuerySchedule

open IndexedFragmentKeys
open QuerySchedule

/-- Execute the extracted shared run/half rounds on a forest. -/
def compressForest (f : ParseForest) : List (Finset ParseSymbol) → ParseForest
  | [] => f
  | S :: ss => compressForest (nextForest f S) ss

/-- The corresponding alternating individual passes. -/
def passList : List (Finset ParseSymbol) → List FragmentPass
  | [] => []
  | S :: ss => .runs :: .half S :: passList ss

/-- A functional schedule extending the extracted finite list. -/
def schedule (ss : List (Finset ParseSymbol)) (j : ℕ) : FragmentPass :=
  if j % 2 = 0 then .runs else .half (ss.getD (j / 2) ∅)

lemma depthTail_le_one : ∀ (r : ℕ) (f : ParseForest), depthTail r f ≤ 1 := by
  intro r
  induction r with
  | zero =>
      intro f
      simp only [depthTail]
      split_ifs <;> norm_num
  | succ r ih =>
      intro f
      simp only [depthTail]
      have hcard : (0 : ℚ) < ((forestAlphabet f).powerset.card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
      apply (div_le_iff₀ hcard).2
      calc
        (∑ side ∈ (forestAlphabet f).powerset,
            depthTail r (nextForest f side)) ≤
            ∑ _side ∈ (forestAlphabet f).powerset, (1 : ℚ) := by
          exact Finset.sum_le_sum fun side _hs => ih (nextForest f side)
        _ = ((forestAlphabet f).powerset.card : ℚ) := by simp
        _ = 1 * ((forestAlphabet f).powerset.card : ℚ) := by ring

lemma exists_side_of_depthTail_lt_one {r : ℕ} {f : ParseForest}
    (h : depthTail (r + 1) f < 1) :
    ∃ S ∈ (forestAlphabet f).powerset, depthTail r (nextForest f S) < 1 := by
  simp only [depthTail] at h
  have hcard : (0 : ℚ) < ((forestAlphabet f).powerset.card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, Finset.empty_mem_powerset _⟩
  by_contra! hn
  have hterm : ∀ S ∈ (forestAlphabet f).powerset,
      depthTail r (nextForest f S) = 1 := by
    intro S hS
    exact le_antisymm (depthTail_le_one r _) (hn S hS)
  have hsum : (∑ S ∈ (forestAlphabet f).powerset,
      depthTail r (nextForest f S)) = ((forestAlphabet f).powerset.card : ℚ) := by
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [hsum, div_self (ne_of_gt hcard)] at h
  exact lt_irrefl 1 h

lemma exists_compressForest {r : ℕ} {f : ParseForest}
    (h : depthTail r f < 1) :
    ∃ ss : List (Finset ParseSymbol), ss.length = r ∧
      forestEdges (compressForest f ss) = 0 := by
  induction r generalizing f with
  | zero =>
      refine ⟨[], rfl, ?_⟩
      simp only [depthTail] at h
      change forestEdges f = 0
      by_cases hf : 0 < forestEdges f
      · simp [hf] at h
      · exact Nat.eq_zero_of_not_pos hf
  | succ r ih =>
      obtain ⟨S, hS, htail⟩ := exists_side_of_depthTail_lt_one h
      obtain ⟨ss, hlen, hdone⟩ := ih htail
      exact ⟨S :: ss, by simp [hlen], hdone⟩

lemma forestEdges_eq_zero_iff {f : ParseForest} :
    forestEdges f = 0 ↔ ∀ s ∈ f, s.length ≤ 1 := by
  induction f with
  | nil => simp [forestEdges]
  | cons s f ih =>
      simp only [forestEdges, List.map_cons, List.sum_cons, List.mem_cons]
      constructor
      · intro h x hx
        have hs : s.length - 1 = 0 := by omega
        have hf : (f.map fun s => s.length - 1).sum = 0 := by omega
        rcases hx with rfl | hx
        · omega
        · exact ih.mp hf x hx
      · intro h
        have hs := h s (Or.inl rfl)
        have hf : forestEdges f = 0 := ih.mpr (fun x hx => h x (Or.inr hx))
        change s.length - 1 + (f.map fun s => s.length - 1).sum = 0
        change (f.map fun s => s.length - 1).sum = 0 at hf
        omega

lemma compressForest_eq_map (f : ParseForest) (ss : List (Finset ParseSymbol)) :
    compressForest f ss = f.map (fun s => topLayer s (passList ss)) := by
  induction ss generalizing f with
  | nil => simp [compressForest, passList, topLayer]
  | cons S ss ih =>
      simp only [compressForest, nextForest, passList, topLayer, FragmentPass.apply]
      rw [ih]
      simp only [List.map_map]
      rfl

lemma passList_length (ss : List (Finset ParseSymbol)) :
    (passList ss).length = 2 * ss.length := by
  induction ss with
  | nil => rfl
  | cons S ss ih =>
      simp only [passList, List.length_cons, ih]
      omega

lemma schedule_kind (ss : List (Finset ParseSymbol)) (j : ℕ) :
    NativeParseInfo.kind (schedule ss j) =
      if j % 2 = 0 then NativeNumericFormation.Pass.runs
      else NativeNumericFormation.Pass.pairs := by
  by_cases h : j % 2 = 0 <;> simp [schedule, h, NativeParseInfo.kind]

lemma schedule_eq_getElem (ss : List (Finset ParseSymbol)) (j : ℕ)
    (hj : j < (passList ss).length) : schedule ss j = (passList ss)[j] := by
  induction ss generalizing j with
  | nil => simp [passList] at hj
  | cons S ss ih =>
      cases j with
      | zero => simp [schedule, passList]
      | succ j =>
          cases j with
          | zero => simp [schedule, passList]
          | succ j =>
              have hshift : schedule (S :: ss) (j + 2) = schedule ss j := by
                have hmod : (j + 2) % 2 = j % 2 := by omega
                have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
                simp [schedule, hmod, hdiv]
              rw [hshift]
              apply ih

lemma schedule_prefix (ss : List (Finset ParseSymbol)) :
    passPrefix (schedule ss) (passList ss).length = passList ss := by
  apply List.ext_getElem
  · simp [passPrefix]
  · intro j hj₁ hj₂
    simp only [passPrefix, List.getElem_map, List.getElem_range]
    exact schedule_eq_getElem ss j hj₂

lemma topLayer_le_one_of_compressForest {f : ParseForest}
    {ss : List (Finset ParseSymbol)}
    (h : forestEdges (compressForest f ss) = 0) :
    ∀ s ∈ f, (topLayer s (passList ss)).length ≤ 1 := by
  intro s hs
  have hmem : topLayer s (passList ss) ∈ compressForest f ss := by
    rw [compressForest_eq_map]
    exact List.mem_map_of_mem hs
  exact forestEdges_eq_zero_iff.mp h _ hmem

lemma scale_pow_sixteen_le (s : ℕ) (hs : 2 ≤ s) :
    (s : ℚ) ^ 16 ≤ ((2 : ℚ) ^ Nat.clog 2 s) ^ 16 := by
  have hspow : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide) s
  calc
    (s : ℚ) ^ 16 ≤ ((2 ^ Nat.clog 2 s : ℕ) : ℚ) ^ 16 := by gcongr
    _ = ((2 : ℚ) ^ Nat.clog 2 s) ^ 16 := by norm_cast

lemma recompression_numeric_bound_at_zero (s : ℕ) (hs : 2 ≤ s) :
    (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) * (s : ℚ) ^ 16 < 1 := by
  let c := Nat.clog 2 s
  let q : ℚ := (3 / 4 : ℚ) ^ 48 * 2 ^ 16
  have hc : 0 < c := Nat.clog_pos (by decide) (by omega)
  have htwo : ((2 : ℚ) ^ c) ^ 16 = ((2 : ℚ) ^ 16) ^ c := by
    calc
      ((2 : ℚ) ^ c) ^ 16 = (2 : ℚ) ^ (c * 16) := (pow_mul _ _ _).symm
      _ = (2 : ℚ) ^ (16 * c) := by rw [Nat.mul_comm]
      _ = ((2 : ℚ) ^ 16) ^ c := pow_mul _ _ _
  have hfactor : (3 / 4 : ℚ) ^ (48 * c) * ((2 : ℚ) ^ c) ^ 16 = q ^ c := by
    rw [pow_mul, htwo]
    exact (mul_pow _ _ _).symm
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by norm_num [q]
  calc
    (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) * (s : ℚ) ^ 16 ≤
        (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) *
          ((2 : ℚ) ^ Nat.clog 2 s) ^ 16 := by
      exact mul_le_mul_of_nonneg_left (scale_pow_sixteen_le s hs) (by positivity)
    _ = q ^ c := hfactor
    _ ≤ q := pow_le_of_le_one hq0 hq1.le (Nat.ne_of_gt hc)
    _ < 1 := hq1

lemma workload_depthTail_zero_lt_one {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    depthTail (FixedScaleController.rounds 0 s) (workloadForest s σ) < 1 := by
  obtain ⟨-, -, hedges, -⟩ := fixed_workload_parse_depth k s 0 σ hk hσ
  have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hs : 2 ≤ s := by
    have hs' := hσ.2.1
    simp only [pow_one] at hpow
    omega
  have hdepth := (shared_recompression_depth (workloadForest s σ)
    (FixedScaleController.rounds 0 s)).2
  have hedgesq : (forestEdges (workloadForest s σ) : ℚ) ≤ (s : ℚ) ^ 16 := by
    exact_mod_cast hedges
  have hr : FixedScaleController.rounds 0 s = 48 * Nat.clog 2 s := by
    simp only [FixedScaleController.rounds, Nat.zero_add]
    omega
  calc
    depthTail (FixedScaleController.rounds 0 s) (workloadForest s σ) ≤
        (3 / 4 : ℚ) ^ (FixedScaleController.rounds 0 s) *
          (forestEdges (workloadForest s σ) : ℚ) := hdepth
    _ ≤ (3 / 4 : ℚ) ^ (FixedScaleController.rounds 0 s) * (s : ℚ) ^ 16 := by
      gcongr
    _ = (3 / 4 : ℚ) ^ (48 * Nat.clog 2 s) * (s : ℚ) ^ 16 := by rw [hr]
    _ < 1 := recompression_numeric_bound_at_zero s hs

/-- One legal schedule simultaneously terminates every text version, every
reporting window, and every admissible query pattern.  `ops` is inside this
workload's existential, exactly as required by the per-scale assembly. -/
theorem schedule_internal {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      (passPrefix ops (FixedScaleController.levels 0 s)).length =
        FixedScaleController.levels 0 s ∧
      (∀ i ≤ σ.length, ∀ P : List ℕ,
        (topLayer ((textAt σ i).map ParseSymbol.letter)
          (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k))))
            (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1) ∧
      (∀ i κ P, σ[i]? = some (.qry κ P) →
        P.length ≤ (textAt σ i).length + k →
        (topLayer ((P.map ParseSymbol.letter))
          (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1) := by
  obtain ⟨hforest, hpatterns, -, -⟩ := fixed_workload_parse_depth k s 0 σ hk hσ
  obtain ⟨ss, hlen, hdone⟩ := exists_compressForest
    (workload_depthTail_zero_lt_one hk hσ)
  have hpasslen : (passList ss).length = FixedScaleController.levels 0 s := by
    rw [passList_length, hlen]
    rfl
  have hprefix : passPrefix (schedule ss) (FixedScaleController.levels 0 s) =
      passList ss := by
    rw [← hpasslen]
    exact schedule_prefix ss
  refine ⟨schedule ss, schedule_kind ss, by simp [passPrefix], ?_, ?_⟩ <;>
    rw [hprefix]
  · intro i h_i P
    have hfullmem : (textAt σ i).map ParseSymbol.letter ∈ workloadForest s σ := by
      have h := hforest i h_i (textAt σ i) (by simp)
        0 (textAt σ i).length (by omega) (by omega)
      simpa [PMEdits.Main.frag] using h
    refine ⟨topLayer_le_one_of_compressForest hdone _ hfullmem, ?_⟩
    intro lo hi hlo hhi
    have hzlo : lo ≤ min (textAt σ i).length (hi + (P.length - k)) := by omega
    have hz : min (textAt σ i).length (hi + (P.length - k)) ≤
        (textAt σ i).length := by omega
    have hmem := hforest i h_i (textAt σ i) (by simp) lo
      (min (textAt σ i).length (hi + (P.length - k))) hzlo hz
    have hmem' : layerSlice ((textAt σ i).map ParseSymbol.letter) lo
        (min (textAt σ i).length (hi + (P.length - k))) ∈ workloadForest s σ := by
      simpa [layerSlice, PMEdits.Main.frag, List.map_drop, List.map_take] using hmem
    exact topLayer_le_one_of_compressForest hdone _ hmem'
  · intro i κ P hi hlen
    have hmem := hpatterns i κ P hi hlen P (by simp)
      0 P.length (by omega) (by omega)
    have hmem' : P.map ParseSymbol.letter ∈ workloadForest s σ := by
      simpa [PMEdits.Main.frag] using hmem
    exact topLayer_le_one_of_compressForest hdone _ hmem'

end DynApproxIdx.Main.WorkloadQuerySchedule

/-!
# Canonical balanced measured trees for arbitrary row lists

The construction is semantic: it does not assert that a native memory image
contains the resulting tree.  It removes the four-row restriction of the old
finite query witness and proves the exact `Sound`/`flatten` fields used by
`PreparedTextIndex`.
-/

namespace DynApproxIdx.Main.Wave14QueryCertificate

open MeasuredSequence

variable {α β : Type}

/-- Group a level from left to right into pairs, except that a final group of
three becomes a ternary node.  In particular, a recursive group never has a
singleton unless the whole input was a singleton. -/
def pairLevel (o : Ops α β) : List (Tree α β) → List (Tree α β)
  | [] => []
  | [a] => [a]
  | [a, b] => [pair o a b]
  | [a, b, c] => [triple o a b c]
  | a :: b :: c :: d :: rest => pair o a b :: pairLevel o (c :: d :: rest)

lemma good_height {o : Ops α β} {h : ℕ} {t : Tree α β}
    (hg : Good o h t) : t.height = h := by
  induction hg <;> simp_all [tip, pair, triple, MeasuredSequence.Tree.height]

lemma pairLevel_flatten (o : Ops α β) (ts : List (Tree α β)) :
    (pairLevel o ts).flatMap Tree.contents = ts.flatMap Tree.contents := by
  induction ts using pairLevel.induct <;>
    simp_all [pairLevel, pair, triple, Tree.contents, List.append_assoc]

lemma pairLevel_length_lt (o : Ops α β) (ts : List (Tree α β))
    (hts : 2 ≤ ts.length) : (pairLevel o ts).length < ts.length := by
  induction ts using pairLevel.induct <;> simp_all [pairLevel] <;> omega

lemma pairLevel_good (o : Ops α β) (h : ℕ) (ts : List (Tree α β))
    (hts : 2 ≤ ts.length) (hg : ∀ t ∈ ts, Good o h t) :
    ∀ t ∈ pairLevel o ts, Good o (h + 1) t := by
  induction ts using pairLevel.induct with
  | case1 => simp at hts
  | case2 a => simp at hts
  | case3 a b =>
      simp only [pairLevel, List.mem_singleton]
      intro t ht
      subst t
      exact Good.two (hg a (by simp)) (hg b (by simp))
  | case4 a b c =>
      simp only [pairLevel, List.mem_singleton]
      intro t ht
      subst t
      exact Good.three (hg a (by simp)) (hg b (by simp)) (hg c (by simp))
  | case5 a b c d rest ih =>
      simp only [pairLevel, List.mem_cons]
      intro t ht
      rcases ht with rfl | ht
      · exact Good.two (hg a (by simp)) (hg b (by simp))
      · exact ih (by simp) (by
          intro u hu
          exact hg u (by simp_all)) t ht

/-- Collapse a uniform-height forest.  The fuel is only a termination aid;
`ofList` supplies its exact input length. -/
def treeOfLevelAux (o : Ops α β) (h : ℕ) : ℕ → List (Tree α β) → Seq α β
  | _, [] => none
  | _, [a] => some a
  | 0, _ :: _ :: _ => none
  | fuel + 1, a :: b :: rest =>
      treeOfLevelAux o (h + 1) fuel (pairLevel o (a :: b :: rest))

lemma treeOfLevelAux_sound (o : Ops α β) (h fuel : ℕ) (ts : List (Tree α β))
    (hg : ∀ t ∈ ts, Good o h t) : Sound o (treeOfLevelAux o h fuel ts) := by
  induction fuel generalizing h ts with
  | zero =>
      cases ts with
      | nil => simp [Sound, treeOfLevelAux]
      | cons a ts =>
          cases ts with
          | nil =>
              intro t ht
              simp only [treeOfLevelAux, Option.mem_some_iff] at ht
              subst t
              have ha := hg a (by simp)
              simpa only [good_height ha] using ha
          | cons b rest => simp [Sound, treeOfLevelAux]
  | succ fuel ih =>
      cases ts with
      | nil => simp [Sound, treeOfLevelAux]
      | cons a ts =>
          cases ts with
          | nil =>
              intro t ht
              simp only [treeOfLevelAux, Option.mem_some_iff] at ht
              subst t
              have ha := hg a (by simp)
              simpa only [good_height ha] using ha
          | cons b rest =>
              simp only [treeOfLevelAux]
              apply ih
              exact pairLevel_good o h _ (by simp) hg

lemma treeOfLevelAux_flatten (o : Ops α β) (h fuel : ℕ) (ts : List (Tree α β))
    (hfuel : ts.length ≤ fuel) :
    flatten (treeOfLevelAux o h fuel ts) = ts.flatMap Tree.contents := by
  induction fuel generalizing h ts with
  | zero =>
      have hnil : ts = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hfuel)
      subst ts
      rfl
  | succ fuel ih =>
      cases ts with
      | nil => rfl
      | cons a ts =>
          cases ts with
          | nil => rfl
          | cons b rest =>
              simp only [treeOfLevelAux]
              rw [ih]
              · exact pairLevel_flatten o _
              · have hlt := pairLevel_length_lt o (a :: b :: rest) (by simp)
                simp only [List.length_cons] at hfuel hlt
                omega

/-- A sound balanced measured sequence with exactly the supplied leaves. -/
def ofList (o : Ops α β) (xs : List α) : Seq α β :=
  treeOfLevelAux o 0 xs.length (xs.map (tip o))

lemma ofList_sound (o : Ops α β) (xs : List α) : Sound o (ofList o xs) := by
  apply treeOfLevelAux_sound
  intro t ht
  simp only [List.mem_map] at ht
  obtain ⟨x, _hx, rfl⟩ := ht
  exact Good.leaf x

lemma tips_flatten (o : Ops α β) (xs : List α) :
    (xs.map (tip o)).flatMap Tree.contents = xs := by
  induction xs <;> simp_all [tip, Tree.contents]

lemma ofList_flatten (o : Ops α β) (xs : List α) : flatten (ofList o xs) = xs := by
  unfold ofList
  rw [treeOfLevelAux_flatten _ _ _ _ (by simp)]
  exact tips_flatten o xs

open IndexedAnchorRows

/-- Specialization to the numeric row trees consumed by indexed reporting. -/
def rowTree (rows : List NumericRow) : RowSeq := ofList operations rows

lemma rowTree_sound (rows : List NumericRow) : Sound operations (rowTree rows) :=
  ofList_sound operations rows

lemma rowTree_flatten (rows : List NumericRow) : flatten (rowTree rows) = rows :=
  ofList_flatten operations rows

/-- A genuinely larger regression: ten leaves, exercising several grouping
levels and both binary and ternary nodes. -/
example : Sound operations (rowTree (List.range 10 |>.map fun n => (n + 1, n + 2))) ∧
    flatten (rowTree (List.range 10 |>.map fun n => (n + 1, n + 2))) =
      (List.range 10 |>.map fun n => (n + 1, n + 2)) := by
  exact ⟨rowTree_sound _, rowTree_flatten _⟩

end DynApproxIdx.Main.Wave14QueryCertificate

/-!
# Semantic `PreparedTextIndex` certificates for a whole workload

The row trees here are canonical abstract witnesses.  A native storage theorem
is still needed to connect them to a physical image; no such storage claim is
made in this file.
-/

namespace DynApproxIdx.Main.Wave14QueryCertificate

open IndexedFragmentKeys NamedFragmentLCE IndexedAnchorRows MeasuredSequence
open IndexedQueryData QuerySchedule WorkloadQuerySchedule

/-- The semantic layer after a finite schedule prefix. -/
def semanticLayers (source : List ParseSymbol) (ops : List FragmentPass) (v : ℕ) :
    List ParseSymbol := topLayer source (ops.take v)

/-- Shift a compression path from level zero to level one across a pointwise
identification of two layer functions. -/
lemma compressionPath_shift {TL TL' : ℕ → List ParseSymbol}
    (h : ∀ v, TL (v + 1) = TL' v) :
    ∀ (level : ℕ) (ops : List FragmentPass),
      CompressionPath TL' level ops → CompressionPath TL (level + 1) ops := by
  intro level ops
  induction ops generalizing level with
  | nil => intro; trivial
  | cons op ops ih =>
      intro hp
      obtain ⟨hhead, htail⟩ := hp
      refine ⟨?_, ih (level + 1) htail⟩
      change TL (level + 1 + 1) = op.apply (TL (level + 1))
      rw [h (level + 1), h level]
      exact hhead

lemma semanticLayers_path (source : List ParseSymbol) (ops : List FragmentPass) :
    CompressionPath (semanticLayers source ops) 0 ops := by
  induction ops generalizing source with
  | nil => trivial
  | cons op ops ih =>
      refine ⟨rfl, ?_⟩
      refine compressionPath_shift
        (TL := semanticLayers source (op :: ops))
        (TL' := semanticLayers (op.apply source) ops) ?_ 0 ops (ih (op.apply source))
      intro v
      rfl

lemma semanticLayers_base (source : List ParseSymbol) (ops : List FragmentPass) :
    semanticLayers source ops 0 = source := rfl

/-- One common finite vocabulary for the parsed text and parsed pattern. -/
def certificateNames (T P : List ℕ) (ops : List FragmentPass) : List ParseSymbol :=
  symbols (build (T.map ParseSymbol.letter) ops) ++
    symbols (build (P.map ParseSymbol.letter) ops)

lemma certificateNames_text (T P : List ℕ) (ops : List FragmentPass) :
    ∀ s ∈ symbols (build (T.map ParseSymbol.letter) ops), s ∈ certificateNames T P ops := by
  intro s hs
  exact List.mem_append_left _ hs

lemma certificateNames_pattern (T P : List ℕ) (ops : List FragmentPass) :
    ∀ s ∈ symbols (build (P.map ParseSymbol.letter) ops), s ∈ certificateNames T P ops := by
  intro s hs
  exact List.mem_append_right _ hs

/-- The canonical tree on exactly the packed parse runs at level `v`. -/
def certificateTree (T : List ℕ) (ops : List FragmentPass) (v : ℕ) : RowSeq :=
  rowTree ((parseRuns (topLayer (T.map ParseSymbol.letter) (ops.take v))).map packed)

/-- Construct every field of the published text-index certificate.  No bound
on the number of rows and no assumption on `v` is needed. -/
theorem preparedTextIndex_of_finished_windows
    (P : List ℕ) (k : ℕ) (ops : List FragmentPass) (v : ℕ) (T : List ℕ)
    (names : List ParseSymbol)
    (hfinished : (topLayer (T.map ParseSymbol.letter) ops).length ≤ 1)
    (hnames : ∀ s ∈ symbols (build (T.map ParseSymbol.letter) ops), s ∈ names)
    (hwindows : ∀ lo hi, lo ≤ hi → hi ≤ T.length →
      (topLayer (layerSlice (T.map ParseSymbol.letter) lo
        (min T.length (hi + (P.length - k)))) ops).length ≤ 1) :
    PreparedTextIndex P k ops v T (semanticLayers (T.map ParseSymbol.letter) ops)
      names (certificateTree T ops v) (fun x => x.spell.length) := by
  refine {
    path := semanticLayers_path _ _
    base := rfl
    finished := ?_
    names_cover := hnames
    tree_sound := rowTree_sound _
    tree_flatten := rowTree_flatten _
    widths := fun _ => rfl
    windows := hwindows }
  simpa [semanticLayers] using hfinished

/-- All semantic index premises for every residual query in one restricted
workload, under one legal standard-height schedule. -/
theorem exists_preparedTextIndex_at_standard_height {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      ∀ i κ P, σ[i]? = some (.qry κ P) →
        P.length ≤ (textAt σ i).length + k →
        let passes := passPrefix ops (FixedScaleController.levels 0 s)
        (∀ v, PreparedTextIndex P k passes v (textAt σ i)
          (semanticLayers ((textAt σ i).map ParseSymbol.letter) passes)
          (certificateNames (textAt σ i) P passes)
          (certificateTree (textAt σ i) passes v) (fun x => x.spell.length)) ∧
        CompressionPath (semanticLayers (P.map ParseSymbol.letter) passes) 0 passes ∧
        semanticLayers (P.map ParseSymbol.letter) passes 0 = P.map ParseSymbol.letter ∧
        (semanticLayers (P.map ParseSymbol.letter) passes passes.length).length ≤ 1 ∧
        (∀ s ∈ symbols (build (P.map ParseSymbol.letter) passes),
          s ∈ certificateNames (textAt σ i) P passes) := by
  obtain ⟨ops, hkind, _hlen, htext, hpattern⟩ :=
    schedule_internal hk hσ
  refine ⟨ops, hkind, ?_⟩
  intro i κ P hi hplen
  have hilt : i < σ.length := by
    by_contra hn
    have hnone : σ[i]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hi
    contradiction
  obtain ⟨hfinished, hwindows⟩ := htext i hilt.le P
  have hpfinished := hpattern i κ P hi hplen
  dsimp only
  refine ⟨?_, semanticLayers_path _ _, rfl, ?_, certificateNames_pattern _ _ _⟩ 
  · intro v
    exact preparedTextIndex_of_finished_windows P k _ v (textAt σ i)
      (certificateNames (textAt σ i) P _) hfinished
      (certificateNames_text _ _ _) hwindows
  · simpa [semanticLayers] using hpfinished

end DynApproxIdx.Main.Wave14QueryCertificate
#print axioms DynApproxIdx.Main.WorkloadQuerySchedule.schedule_internal
#print sorries DynApproxIdx.Main.WorkloadQuerySchedule.schedule_internal
#print axioms DynApproxIdx.Main.Wave14QueryCertificate.rowTree_sound
#print sorries DynApproxIdx.Main.Wave14QueryCertificate.rowTree_sound
#print axioms DynApproxIdx.Main.Wave14QueryCertificate.rowTree_flatten
#print sorries DynApproxIdx.Main.Wave14QueryCertificate.rowTree_flatten
#print axioms DynApproxIdx.Main.Wave14QueryCertificate.preparedTextIndex_of_finished_windows
#print sorries DynApproxIdx.Main.Wave14QueryCertificate.preparedTextIndex_of_finished_windows
#print axioms DynApproxIdx.Main.Wave14QueryCertificate.exists_preparedTextIndex_at_standard_height
#print sorries DynApproxIdx.Main.Wave14QueryCertificate.exists_preparedTextIndex_at_standard_height


open DynApproxIdx.Main DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.QuerySchedule
     DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.NativeNumericFormation
     DynApproxIdx.Main.FixedScaleController in
theorem solution {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ∃ ops : ℕ → FragmentPass,
      (∀ j, NativeParseInfo.kind (ops j) =
        if j % 2 = 0 then NativeNumericFormation.Pass.runs
        else NativeNumericFormation.Pass.pairs) ∧
      (passPrefix ops (FixedScaleController.levels 0 s)).length =
        FixedScaleController.levels 0 s ∧
      (∀ i ≤ σ.length, ∀ P : List ℕ,
        (topLayer ((textAt σ i).map ParseSymbol.letter)
          (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1 ∧
        ∀ lo hi, lo ≤ hi → hi ≤ (textAt σ i).length →
          (topLayer (layerSlice ((textAt σ i).map ParseSymbol.letter) lo
            (min (textAt σ i).length (hi + (P.length - k))))
            (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1) ∧
      (∀ i κ P, σ[i]? = some (.qry κ P) →
        P.length ≤ (textAt σ i).length + k →
        (topLayer ((P.map ParseSymbol.letter))
          (passPrefix ops (FixedScaleController.levels 0 s))).length ≤ 1) :=
  DynApproxIdx.Main.WorkloadQuerySchedule.schedule_internal hk hσ
