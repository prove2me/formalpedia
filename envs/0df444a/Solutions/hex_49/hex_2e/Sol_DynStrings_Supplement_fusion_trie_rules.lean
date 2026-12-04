-- Prove2me | solution 1 for DynStrings.Supplement.fusion_trie_rules
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T23:31:10.918686+00:00
-- url     : https://prove2.me/submissions/ce1cc695-d5d4-4a34-afe3-795cbb51ce22

import Definitions.hex_51.hex_7b.Def_DynStrings_Supplement_FusionTrie

namespace DynStrings.Supplement.FusionTrie

theorem agreeAbove.symm {a b p : ℕ} (h : agreeAbove a b p) : agreeAbove b a p :=
  fun i hi => (h i hi).symm

theorem agreeAbove.trans {a b c p : ℕ} (ha : agreeAbove a b p) (hb : agreeAbove b c p) :
    agreeAbove a c p := fun i hi => (ha i hi).trans (hb i hi)

private theorem xor_ne_zero {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro he
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit := congrArg (fun v : ℕ => v.testBit i) he
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_symm (a b : ℕ) : branchBit a b = branchBit b a := by
  unfold branchBit
  rw [Nat.xor_comm]

theorem differ_at_branch {a b : ℕ} (h : a ≠ b) :
    a.testBit (branchBit a b) ≠ b.testBit (branchBit a b) := by
  have hbit := Nat.testBit_log2 (xor_ne_zero h)
  change (a ^^^ b).testBit (branchBit a b) = true at hbit
  intro he
  rw [Nat.testBit_xor, he] at hbit
  simp at hbit

theorem agree_above_branch (a b : ℕ) : agreeAbove a b (branchBit a b) := by
  intro i hi
  have hn : a ^^^ b < 2 ^ i :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hbit := Nat.testBit_lt_two_pow hn
  rw [Nat.testBit_xor] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_eq {a b j : ℕ} (ha : agreeAbove a b j) (hd : a.testBit j ≠ b.testBit j) :
    branchBit a b = j := by
  have hne : a ≠ b := fun he => hd (he ▸ rfl)
  have hb := differ_at_branch hne
  apply le_antisymm
  · by_contra! htop
    exact hb (ha _ htop)
  · by_contra! hlow
    exact hd (agree_above_branch _ _ _ hlow)

/-- Comparison is decided by the highest differing bit. -/
theorem branch_bits_of_lt {a b : ℕ} (h : a < b) :
    a.testBit (branchBit a b) = false ∧ b.testBit (branchBit a b) = true := by
  have hd := differ_at_branch h.ne
  have ha := agree_above_branch a b
  cases ha' : a.testBit (branchBit a b) <;> cases hb' : b.testBit (branchBit a b)
  · exact False.elim (hd (ha'.trans hb'.symm))
  · exact ⟨rfl, rfl⟩
  · exact False.elim ((Nat.not_lt_of_ge h.le) (Nat.lt_of_testBit _ hb' ha' ha.symm))
  · exact False.elim (hd (ha'.trans hb'.symm))

/-- There is at most one row for a query. Two distinct keys take
opposite directions at their shared branch. -/
theorem matches_unique {keys : Finset ℕ} {query a b : ℕ}
    (ha : Matches keys query a) (hb : Matches keys query b) : a = b := by
  by_contra hn
  have h₁ := ha.2 b hb.1 (fun he => hn he.symm)
  have h₂ := hb.2 a ha.1 hn
  rw [branchBit_symm b a] at h₂
  exact differ_at_branch hn (h₁.symm.trans h₂)

/-- The key of least XOR distance from the query follows all of the
query's branches. This proves existence without any machine assumption. -/
theorem exists_match (keys : Finset ℕ) (hkeys : keys.Nonempty) (query : ℕ) :
    ∃ key, Matches keys query key := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image keys (fun key => query ^^^ key) hkeys
  refine ⟨y, hy, ?_⟩
  intro z hz hzy
  let j := branchBit y z
  have hdiff : y.testBit j ≠ z.testBit j := differ_at_branch hzy.symm
  have ha : agreeAbove y z j := agree_above_branch _ _
  by_contra hno
  change query.testBit j ≠ y.testBit j at hno
  have hqz : query.testBit j = z.testBit j := by
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> cases hz' : z.testBit j <;> simp_all
  have hsmall : (query ^^^ z).testBit j = false := by simp [Nat.testBit_xor, hqz]
  have hlarge : (query ^^^ y).testBit j = true := by
    rw [Nat.testBit_xor]
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> simp_all
  have hbetter : query ^^^ z < query ^^^ y := by
    apply Nat.lt_of_testBit j hsmall hlarge
    intro i hi
    simp only [Nat.testBit_xor, ha i hi]
  exact (Nat.not_lt_of_ge (hmin z hz)) hbetter

/-- If a nearby witness shares the query's prefix above a bit, the
matched key shares that prefix as well. -/
private theorem match_agreesAbove_witness {keys : Finset ℕ} {query key witness j : ℕ}
    (hm : Matches keys query key) (hmem : witness ∈ keys) (hnear : agreeAbove query witness j) :
    agreeAbove key witness j := by
  by_cases he : key = witness
  · subst witness
    exact fun _ _ => rfl
  · intro i hi
    by_contra hbit
    have ht : j < branchBit key witness := by
      by_contra! hle
      exact hbit (agree_above_branch _ _ i (hle.trans_lt hi))
    have hmatched := hm.2 witness hmem (fun e => he e.symm)
    exact differ_at_branch he (hmatched.symm.trans (hnear _ ht))

/-- At the first discrepancy between a query and its matched key, all
keys with the same higher prefix take the matched key's direction. -/
private theorem block_direction {keys : Finset ℕ} {query y z : ℕ}
    (hy : Matches keys query y) (hz : z ∈ keys) (hneq : query ≠ y)
    (hpr : agreeAbove y z (branchBit query y)) :
    y.testBit (branchBit query y) = z.testBit (branchBit query y) := by
  by_contra hbit
  have he : y ≠ z := fun he => hbit (he ▸ rfl)
  have hbranch := branchBit_eq hpr hbit
  exact differ_at_branch hneq (hbranch ▸ hy.2 z hz he.symm)

private theorem clearBelow_bits (x j i : ℕ) :
    (clearBelow x j).testBit i = if i < j then false else x.testBit i := by
  unfold clearBelow
  rw [Nat.testBit_shiftLeft]
  by_cases hi : i < j
  · simp [hi, show ¬ j ≤ i from by omega]
  · have hij : j ≤ i := by omega
    simp [hi, hij, Nat.add_sub_of_le hij]

private theorem setBelow_bits (x j i : ℕ) :
    (setBelow x j).testBit i = if i < j then true else x.testBit i := by
  by_cases hi : i < j <;> simp [setBelow, Nat.testBit_or, hi]

private theorem between_agreeAbove {a b z j : ℕ} (hab : agreeAbove a b j) (haz : a < z)
    (hzb : z < b) : agreeAbove a z j := by
  by_contra h
  have hj : j < branchBit a z := by
    by_contra! he
    exact h fun i hi => agree_above_branch a z i (he.trans_lt hi)
  obtain ⟨ha, hz⟩ := branch_bits_of_lt haz
  have hbad : b.testBit (branchBit a z) = false := (hab _ hj).symm.trans ha
  have hhigh : agreeAbove b z (branchBit a z) := by
    intro i hi
    exact (hab i (hj.trans hi)).symm.trans (agree_above_branch _ _ i hi)
  exact (Nat.not_lt_of_ge hzb.le) (Nat.lt_of_testBit _ hbad hz hhigh)

private theorem same_block_diff_lt {a b j : ℕ} (hne : a ≠ b) (hpr : agreeAbove a b j)
    (hbit : a.testBit j = b.testBit j) : branchBit a b < j := by
  by_contra! hge
  by_cases he : branchBit a b = j
  · exact differ_at_branch hne (he.symm ▸ hbit)
  · exact differ_at_branch hne (hpr _ (lt_of_le_of_ne hge (fun e => he e.symm)))

/-- Clearing the bits below the first discrepancy and matching again
returns the strict successor when the original match was larger. -/
theorem successor_from_matching {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : query < first)
    (hanswer : Matches keys (clearBelow query (branchBit query first)) answer) :
    query < answer ∧ answer ∈ keys ∧ ∀ z ∈ keys, query < z → answer ≤ z := by
  let j := branchBit query first
  let q := clearBelow query j
  have hqx : agreeAbove q query j := by
    intro i hi
    simp [q, clearBelow_bits, Nat.not_lt_of_ge hi.le]
  have hxf : agreeAbove query first j := agree_above_branch _ _
  have haf : agreeAbove answer first j :=
    match_agreesAbove_witness hanswer hfirst.1 (hqx.trans hxf)
  have hxa : agreeAbove query answer j := hxf.trans haf.symm
  obtain ⟨hxb, hfb⟩ := branch_bits_of_lt hlt
  have hab : answer.testBit j = true :=
    (block_direction hfirst hanswer.1 hlt.ne haf.symm).symm.trans hfb
  have hxlt : query < answer := Nat.lt_of_testBit j hxb hab hxa
  refine ⟨hxlt, hanswer.1, ?_⟩
  intro z hz hxz
  by_contra! hza
  have hxz' := between_agreeAbove hxa hxz hza
  have hfz := hxf.symm.trans hxz'
  have hza' : agreeAbove z answer j := hfz.symm.trans haf.symm
  have hzb : z.testBit j = true := (block_direction hfirst hz hlt.ne hfz).symm.trans hfb
  have hdiff := same_block_diff_lt hza.ne hza' (hzb.trans hab.symm)
  have hb := (branch_bits_of_lt hza).2
  rw [branchBit_symm] at hb hdiff
  have hq : q.testBit (branchBit answer z) = false := by simp [q, clearBelow_bits, hdiff]
  have hmatch := hanswer.2 z hz hza.ne
  change q.testBit (branchBit answer z) = answer.testBit (branchBit answer z) at hmatch
  rw [hq, hb] at hmatch
  contradiction

/-- Setting the bits below the first discrepancy and matching again
returns the strict predecessor when the original match was smaller. -/
theorem predecessor_from_matching {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : first < query)
    (hanswer : Matches keys (setBelow query (branchBit query first)) answer) :
    answer < query ∧ answer ∈ keys ∧ ∀ z ∈ keys, z < query → z ≤ answer := by
  let j := branchBit query first
  let q := setBelow query j
  have hqx : agreeAbove q query j := by
    intro i hi
    simp [q, setBelow_bits, Nat.not_lt_of_ge hi.le]
  have hxf : agreeAbove query first j := agree_above_branch _ _
  have haf : agreeAbove answer first j :=
    match_agreesAbove_witness hanswer hfirst.1 (hqx.trans hxf)
  have hax : agreeAbove answer query j := haf.trans hxf.symm
  obtain ⟨hfb, hxb⟩ := branch_bits_of_lt hlt
  rw [branchBit_symm first query] at hfb hxb
  have hab : answer.testBit j = false :=
    (block_direction hfirst hanswer.1 (fun e => hlt.ne e.symm) haf.symm).symm.trans hfb
  have halt : answer < query := Nat.lt_of_testBit j hab hxb hax
  refine ⟨halt, hanswer.1, ?_⟩
  intro z hz hzx
  by_contra! haz
  have haz' := between_agreeAbove hax haz hzx
  have hfz := haf.symm.trans haz'
  have hzb : z.testBit j = false := (block_direction hfirst hz (fun e => hlt.ne e.symm) hfz).symm.trans hfb
  have hdiff := same_block_diff_lt haz.ne haz' (hab.trans hzb.symm)
  have hb := (branch_bits_of_lt haz).1
  have hq : q.testBit (branchBit answer z) = true := by simp [q, setBelow_bits, hdiff]
  have hmatch := hanswer.2 z hz (fun e => haz.ne e.symm)
  change q.testBit (branchBit answer z) = answer.testBit (branchBit answer z) at hmatch
  rw [hq, hb] at hmatch
  contradiction

open Classical in
private theorem changed_branch {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    let j := branchBit query first
    if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first := by
  classical
  let j := branchBit query first
  have hqf : query ≠ first := fun e => hq (e.symm ▸ hfirst.1)
  have hqk : query ≠ key := fun e => hq (e.symm ▸ hk)
  have hPrefix : agreeAbove query first j := agree_above_branch _ _
  change (if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first)
  by_cases hsame : agreeAbove first key j
  · rw [if_pos hsame]
    have hbit := block_direction hfirst hk hqf hsame
    apply branchBit_eq (hsame.symm.trans hPrefix.symm)
    intro he
    exact differ_at_branch hqf (he.symm.trans hbit.symm)
  · rw [if_neg hsame]
    have hj : j < branchBit key first := by
      by_contra! hle
      exact hsame (fun b hb => (agree_above_branch _ _ b (hle.trans_lt hb)).symm)
    refine ⟨hj, ?_⟩
    apply branchBit_eq
    · exact fun i hi => (agree_above_branch _ _ i hi).trans (hPrefix i (hj.trans hi)).symm
    · intro he
      have hne : key ≠ first := by
        intro hkf
        exact hsame fun _ _ => by rw [hkf]
      exact differ_at_branch hne (he.trans (hPrefix _ hj))

open Classical in
/-- Inserting a fresh key changes old rows only in the discrepancy
column and only in the corresponding prefix block. -/
theorem cares_insert_existing {keys : Finset ℕ} {query first key bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    Cares (insert query keys) key bit ↔ Cares keys key bit ∨
      (bit = branchBit query first ∧ agreeAbove first key (branchBit query first)) := by
  classical
  let j := branchBit query first
  have hne : query ≠ key := fun e => hq (e.symm ▸ hk)
  constructor
  · rintro ⟨z, hz, hzk, hr⟩
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      have h := changed_branch hfirst hq hk
      by_cases habove : agreeAbove first key j
      · have he : branchBit key query = j := by simpa only [j, if_pos habove] using h
        exact Or.inr ⟨hr.symm.trans he, habove⟩
      · have he : j < branchBit key first ∧ branchBit key query = branchBit key first := by
          simpa only [j, if_neg habove] using h
        have hne' : first ≠ key := by
          intro ht
          exact habove (fun _ _ => by rw [ht])
        exact Or.inl ⟨first, hfirst.1, hne', he.2.symm.trans hr⟩
    · exact Or.inl ⟨z, hz, hzk, hr⟩
  · rintro (⟨z, hz, hzk, hr⟩ | ⟨rfl, ha⟩)
    · exact ⟨z, Finset.mem_insert_of_mem hz, hzk, hr⟩
    · have he : branchBit key query = j := by
        simpa only [j, if_pos ha] using changed_branch hfirst hq hk
      exact ⟨query, Finset.mem_insert_self _ _, hne, he⟩

open Classical in
/-- The new row takes the new branch, inherits the old match's tested
positions above it, and has no tests below it. -/
theorem cares_insert_new {keys : Finset ℕ} {query first bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) :
    Cares (insert query keys) query bit ↔ bit = branchBit query first ∨
      (branchBit query first < bit ∧ Cares keys first bit) := by
  classical
  let j := branchBit query first
  have hne : first ≠ query := fun e => hq (e ▸ hfirst.1)
  constructor
  · rintro ⟨z, hz, hzq, hr⟩
    have hz' := (Finset.mem_insert.mp hz).resolve_left hzq
    have h := changed_branch hfirst hq hz'
    rw [branchBit_symm query z] at hr
    by_cases habove : agreeAbove first z j
    · have he : branchBit z query = j := by simpa only [j, if_pos habove] using h
      exact Or.inl (hr.symm.trans he)
    · have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg habove] using h
      have hzfirst : z ≠ first := by
        intro ht
        exact habove (fun _ _ => by rw [ht])
      have hzbit : branchBit first z = bit :=
        (branchBit_symm first z).trans (he.2.symm.trans hr)
      exact Or.inr ⟨he.1.trans_eq ((branchBit_symm z first).trans hzbit), z, hz', hzfirst, hzbit⟩
  · rintro (rfl | ⟨hj, z, hz, hzf, hzbit⟩)
    · exact ⟨first, Finset.mem_insert_of_mem hfirst.1, hne, rfl⟩
    · have hd : ¬ agreeAbove first z j := by
        intro ha
        exact differ_at_branch (fun e => hzf e.symm) (ha _ (hzbit.symm ▸ hj))
      have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg hd] using changed_branch hfirst hq hz
      exact ⟨z, Finset.mem_insert_of_mem hz, fun e => hq (e ▸ hz),
        (branchBit_symm query z).trans (he.2.trans ((branchBit_symm z first).trans hzbit))⟩

theorem rank_from_successor_match {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : query < first)
    (hanswer : Matches keys (clearBelow query (branchBit query first)) answer) :
    keyRank keys query = keyRank keys answer := by
  obtain ⟨hqa, ham, hleast⟩ := successor_from_matching hfirst hlt hanswer
  have hnot : query ∉ keys := by
    intro hq
    have hmatch : Matches keys query query := ⟨hq, fun _ _ _ => rfl⟩
    exact hlt.ne (matches_unique hmatch hfirst)
  unfold keyRank
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hzm, hzq⟩
    exact ⟨hzm, hzq.trans hqa⟩
  · rintro ⟨hzm, hza⟩
    refine ⟨hzm, ?_⟩
    by_contra! hqz
    have hlt' : query < z := lt_of_le_of_ne hqz (fun e => hnot (e.symm ▸ hzm))
    exact (Nat.not_lt_of_ge (hleast z hzm hlt')) hza

theorem rank_from_predecessor_match {keys : Finset ℕ} {query first answer : ℕ}
    (hfirst : Matches keys query first) (hlt : first < query)
    (hanswer : Matches keys (setBelow query (branchBit query first)) answer) :
    keyRank keys query = keyRank keys answer + 1 := by
  obtain ⟨haq, ham, hgreatest⟩ := predecessor_from_matching hfirst hlt hanswer
  have he : keys.filter (· < query) = insert answer (keys.filter (· < answer)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzm, hzq⟩
      have hle := hgreatest z hzm hzq
      rcases lt_or_eq_of_le hle with hl | rfl
      · exact Or.inr ⟨hzm, hl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hzm, hza⟩)
      · exact ⟨ham, haq⟩
      · exact ⟨hzm, hza.trans haq⟩
  unfold keyRank
  rw [he, Finset.card_insert_of_notMem]
  simp

end DynStrings.Supplement.FusionTrie

open DynStrings.Supplement.FusionTrie

theorem solution :
  (∀ (keys : Finset ℕ) (query : ℕ), keys.Nonempty → ∃! key, Matches keys query key) ∧
  (∀ (keys : Finset ℕ) (query first answer : ℕ), Matches keys query first →
    query < first → Matches keys (clearBelow query (branchBit query first)) answer →
    keyRank keys query = keyRank keys answer) ∧
  (∀ (keys : Finset ℕ) (query first answer : ℕ), Matches keys query first →
    first < query → Matches keys (setBelow query (branchBit query first)) answer →
    keyRank keys query = keyRank keys answer + 1) ∧
  (∀ (keys : Finset ℕ) (query first key bit : ℕ), Matches keys query first →
    query ∉ keys → key ∈ keys →
    (Cares (insert query keys) key bit ↔ Cares keys key bit ∨
      (bit = branchBit query first ∧ agreeAbove first key (branchBit query first)))) ∧
  (∀ (keys : Finset ℕ) (query first bit : ℕ), Matches keys query first →
    query ∉ keys →
    (Cares (insert query keys) query bit ↔ bit = branchBit query first ∨
      (branchBit query first < bit ∧ Cares keys first bit))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro keys query hn
    obtain ⟨key, hk⟩ := exists_match keys hn query
    exact ⟨key, hk, fun key' hk' => matches_unique hk' hk⟩
  · intro keys query first answer hf hq ha
    exact rank_from_successor_match hf hq ha
  · intro keys query first answer hf hq ha
    exact rank_from_predecessor_match hf hq ha
  · intro keys query first key bit hf hn hk
    exact cares_insert_existing hf hn hk
  · intro keys query first bit hf hn
    exact cares_insert_new hf hn
