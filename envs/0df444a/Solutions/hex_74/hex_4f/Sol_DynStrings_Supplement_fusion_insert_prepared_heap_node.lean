-- Prove2me | solution 1 for DynStrings.Supplement.fusion_insert_prepared_heap_node
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T02:32:29.885076+00:00
-- url     : https://prove2.me/submissions/03aea0e8-7c23-4769-b029-f1296fbd68bf

import Definitions.hex_9e.hex_db.Def_DynStrings_Supplement_FusionPreparedInsert

namespace DynStrings.Supplement.FusionFields

theorem pack_bound (width : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ (width * xs.length) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hb : 0 < 2 ^ width := by positivity
    have hx := h x (by simp)
    have hh := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [pack, List.length_cons, Nat.mul_succ, pow_add]
    have hp : 2 ^ width * (pack width xs + 1) ≤ 2 ^ width * 2 ^ (width * xs.length) :=
      Nat.mul_le_mul_left _ hh
    rw [Nat.mul_add, mul_one] at hp
    rw [Nat.mul_comm (2 ^ (width * xs.length))]
    omega

private theorem pack_replicate (width rows x : ℕ) :
    pack width (List.replicate rows x) = x * ones width rows := by
  induction rows with
  | zero => simp [ones, pack]
  | succ r ih =>
    simp only [List.replicate_succ, pack, ih]
    change 2 ^ width * (x * ones width r) + x = x * (2 ^ width * ones width r + 1)
    ring

theorem pack_testBit (width : ℕ) (xs : List ℕ)
    (hbounded : ∀ x ∈ xs, x < 2 ^ width) (i j : ℕ) (hj : j < width) :
    (pack width xs).testBit (width * i + j) = (xs[i]?.getD 0).testBit j := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := hbounded x (by simp)
    cases i with
    | zero =>
      simp only [pack, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.getD_some,
        Nat.testBit_two_pow_mul_add _ hx, if_pos hj]
    | succ i =>
      have hpos : ¬ width * (i + 1) + j < width := by rw [Nat.mul_succ]; omega
      have hsub : width * (i + 1) + j - width = width * i + j := by rw [Nat.mul_succ]; omega
      simp only [pack, List.getElem?_cons_succ, Nat.testBit_two_pow_mul_add _ hx, if_neg hpos, hsub]
      exact ih (fun a ha => hbounded a (List.mem_cons_of_mem _ ha)) i

private theorem pack_congr₂ (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (op : ℕ → ℕ → ℕ) (bitop : Bool → Bool → Bool)
    (hzero : bitop false false = false)
    (hbit : ∀ a b i, (op a b).testBit i = bitop (a.testBit i) (b.testBit i))
    (hx : ∀ x ∈ xs, x < 2 ^ width) (hy : ∀ y ∈ ys, y < 2 ^ width)
    (hxy : ∀ x ∈ xs.zipWith op ys, x < 2 ^ width) :
    op (pack width xs) (pack width ys) = pack width (xs.zipWith op ys) := by
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / width
  let j := k % width
  have hj : j < width := Nat.mod_lt _ hw
  have hk : k = width * i + j := by
    dsimp [i, j]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hk, hbit, pack_testBit _ _ hx i j hj, pack_testBit _ _ hy i j hj,
    pack_testBit _ _ hxy i j hj]
  by_cases hi : i < xs.length
  · have hi' : i < ys.length := hl ▸ hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.map₂_some_some, Option.getD_some, hbit]
  · have hi' : ys.length ≤ i := hl ▸ Nat.le_of_not_gt hi
    simp only [List.getElem?_zipWith, List.getElem?_eq_none (Nat.le_of_not_gt hi),
      List.getElem?_eq_none hi', Option.map₂_none_left, Option.getD_none, Nat.zero_testBit, hzero]

private theorem mem_zip_values {α β γ : Type*} {op : α → β → γ}
    {xs : List α} {ys : List β} {v : γ} (h : v ∈ xs.zipWith op ys) :
    ∃ x ∈ xs, ∃ y ∈ ys, v = op x y := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases List.mem_cons.mp h with he | hm
      · exact ⟨x, by simp, y, by simp, he⟩
      · obtain ⟨u, hu, t, ht, he⟩ := ih hm
        exact ⟨u, List.mem_cons_of_mem _ hu, t, List.mem_cons_of_mem _ ht, he⟩

theorem pack_and (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs &&& pack width ys = pack width (xs.zipWith (· &&& ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· &&& ·) (· && ·) rfl Nat.testBit_and hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.and_lt_two_pow x (hy y hy')

theorem pack_xor (width : ℕ) (hw : 0 < width) (xs ys : List ℕ)
    (hl : xs.length = ys.length) (hx : ∀ x ∈ xs, x < 2 ^ width)
    (hy : ∀ x ∈ ys, x < 2 ^ width) :
    pack width xs ^^^ pack width ys = pack width (xs.zipWith (· ^^^ ·) ys) := by
  apply pack_congr₂ width hw xs ys hl (· ^^^ ·) Bool.xor rfl Nat.testBit_xor hx hy
  intro a ha
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_zip_values ha
  exact Nat.xor_lt_two_pow (hx x hx') (hy y hy')

private theorem pack_add_same (width x y : ℕ) (xs ys : List ℕ) :
    pack width (x :: xs) + pack width (y :: ys) =
    2 ^ width * (pack width xs + pack width ys) + (x + y) := by
  simp only [pack]
  ring

theorem pack_add (width : ℕ) (xs ys : List ℕ) (hl : xs.length = ys.length) :
    pack width xs + pack width ys = pack width (xs.zipWith (· + ·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h := ih ys (by simpa using hl)
      rw [pack_add_same, h]
      rfl

private theorem pack_sub_add (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width (xs.zipWith (· - ·) ys) + pack width ys = pack width xs := by
  induction h with
  | nil => simp [pack]
  | cons hxy hrest ih =>
    rw [List.zipWith_cons_cons, pack_add_same, ih, Nat.sub_add_cancel hxy]
    rfl

theorem pack_sub (width : ℕ) {xs ys : List ℕ} (h : List.Forall₂ (· ≥ ·) xs ys) :
    pack width xs - pack width ys = pack width (xs.zipWith (· - ·) ys) := by
  have hh := pack_sub_add width h
  omega

private theorem zip_const_left {α β γ : Type*} (x : α) (ys : List β) (op : α → β → γ) :
    (List.replicate ys.length x).zipWith op ys = ys.map (op x) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem zip_const_right {α β γ : Type*} (xs : List α) (y : β) (op : α → β → γ) :
    xs.zipWith op (List.replicate xs.length y) = xs.map (fun x => op x y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem pack_add_const (r : ℕ) (xs : List ℕ) (u : ℕ) :
    pack r xs + pack r (List.replicate xs.length u) = pack r (xs.map (· + u)) := by
  rw [pack_add _ _ _ (by simp), zip_const_right]

private theorem pack_sub_const (r : ℕ) (xs : List ℕ) (u : ℕ) (h : ∀ x ∈ xs, u ≤ x) :
    pack r xs - pack r (List.replicate xs.length u) = pack r (xs.map (· - u)) := by
  have hp : List.Forall₂ (· ≥ ·) xs (List.replicate xs.length u) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  rw [pack_sub _ hp, zip_const_right]

private theorem highBit_lt (width : ℕ) (hw : 0 < width) : 2 ^ (width - 1) < 2 ^ width :=
  Nat.pow_lt_pow_right (by decide) (by omega)

private theorem width_double (width : ℕ) (hw : 0 < width) :
    2 ^ width = 2 * 2 ^ (width - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hw]

private theorem isolate_guard (s a : ℕ) :
    (a ^^^ 2 ^ s) &&& 2 ^ s = if a.testBit s then 0 else 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : s = i
  · subst i
    cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_self]
  · cases ha : a.testBit s <;> simp [ha, Nat.testBit_two_pow_of_ne hi]

private theorem packed_isolate_guard (width : ℕ) (hw : 0 < width) (xs : List ℕ)
    (hx : ∀ a ∈ xs, a < 2 ^ width) :
    ((pack width xs ^^^ guards width xs.length) &&& guards width xs.length) =
      pack width (xs.map fun x => if x.testBit (width - 1) then 0 else 2 ^ (width - 1)) := by
  let H := 2 ^ (width - 1)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hr : ∀ y ∈ List.replicate xs.length H, y < 2 ^ width := by
    simpa using fun _ => hH
  have hxor : ∀ z ∈ xs.map (fun x => x ^^^ H), z < 2 ^ width := by
    intro a ha
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp ha
    exact Nat.xor_lt_two_pow (hx x h) hH
  change (pack width xs ^^^ pack width (List.replicate xs.length H)) &&&
      pack width (List.replicate xs.length H) = _
  rw [pack_xor width hw _ _ (by simp) hx hr, zip_const_right]
  rw [pack_and width hw _ _ (by simp) hxor hr]
  rw [show xs.length = (xs.map (· ^^^ H)).length by simp, zip_const_right, List.map_map]
  apply congrArg (pack width)
  apply List.map_congr_left
  intro x _
  exact isolate_guard _ _

private theorem bound_diff (s query branch care : ℕ) (hc : care < 2 ^ s) :
    (query ^^^ branch) &&& care < 2 ^ s := Nat.and_lt_two_pow _ hc

/-- The arithmetic produces one guard bit for precisely the rows whose
cared-for bits match. The subtraction is fieldwise because the guards
prevent a borrow across a field boundary. -/
theorem match_mask (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g =
      pack width (bs.zipWith (fun b c => if rowMatches query b c then 2 ^ (width - 1) else 0) cs) := by
  let H := 2 ^ (width - 1)
  let f := fun b c => (query ^^^ b) &&& c
  let diffs := bs.zipWith f cs
  have hdiff : ∀ u ∈ diffs, u < H := by
    intro u hu
    obtain ⟨b, _, c, hh, rfl⟩ := mem_zip_values hu
    exact bound_diff _ _ _ _ (hc c hh)
  have hH : H < 2 ^ width := highBit_lt width hw
  have hlen : diffs.length = bs.length := by simp [diffs, hl]
  have hdbl : 2 ^ width = 2 * H := width_double width hw
  have hfull : (query * ones width bs.length ^^^ pack width bs) &&& pack width cs = pack width diffs := by
    rw [← pack_replicate, pack_xor width hw _ _ (by simp)]
    · rw [zip_const_left, pack_and width hw _ _ (by simpa using hl)]
      · rw [List.zipWith_map_left]
      · intro z hz
        obtain ⟨b, hh, rfl⟩ := List.mem_map.mp hz
        exact (Nat.xor_lt_two_pow hq (hb b hh)).trans hH
      · exact fun z hz => (hc z hz).trans hH
    · simp only [List.mem_replicate]
      intro z hz
      exact hz.2 ▸ hq.trans hH
    · exact fun z hz => (hb z hz).trans hH
  have hguard : pack width diffs + guards width bs.length =
      pack width (diffs.map (· + H)) := by
    rw [← hlen]
    exact pack_add_const width diffs H
  have hsub : pack width (diffs.map (· + H)) - ones width bs.length =
      pack width (diffs.map (fun u => u + H - 1)) := by
    rw [← hlen]
    have hlength : (diffs.map (· + H)).length = diffs.length := by simp
    unfold ones
    rw [← hlength, pack_sub_const]
    · simp only [List.map_map, Function.comp_def]
    · intro z hz
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
      have hpos : 0 < H := by dsimp [H]; positivity
      omega
  have hbound : ∀ u ∈ diffs.map (fun u => u + H - 1), u < 2 ^ width := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    have hx' := hdiff x hx
    rw [hdbl]
    omega
  have hflag (u : ℕ) (hu : u < H) :
      (if (u + H - 1).testBit (width - 1) then 0 else H) = if u = 0 then H else 0 := by
    by_cases hz : u = 0
    · subst u
      simp [H]
    · have eq : u + H - 1 = 2 ^ (width - 1) + (u - 1) := by omega
      rw [eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show u - 1 < H by omega)]
      simp [hz]
  dsimp only
  rw [hfull, hguard, hsub]
  have hlen' : (diffs.map (fun u => u + H - 1)).length = bs.length := by simp [hlen]
  rw [← hlen', packed_isolate_guard width hw _ hbound, List.map_map]
  simp only [Function.comp_def]
  have hmap : List.map (fun x => if (x + H - 1).testBit (width - 1) then 0 else H) diffs =
      List.map (fun x => if x = 0 then H else 0) diffs :=
    List.map_congr_left fun u hu => hflag u (hdiff u hu)
  rw [hmap]
  simp [diffs, f, H, rowMatches, List.map_zipWith] <;> rfl

/-- The comparison mask is valid before any sortedness assumption.
Each row has its guard bit set exactly when that row is below the query. -/
theorem rank_mask (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let g := guards width xs.length
    let rep := ones width xs.length
    ((((g + pack width xs) - query * rep) ^^^ g) &&& g) =
      pack width (xs.map fun x => if x < query then 2 ^ (width - 1) else 0) := by
  let H := 2 ^ (width - 1)
  let values := xs.map fun u => u + H - query
  have hmul : ∀ u ∈ xs.map (· + H), query ≤ u := by
    intro u hu
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
    omega
  have hraw : guards width xs.length + pack width xs - query * ones width xs.length =
      pack width values := by
    rw [← pack_replicate, Nat.add_comm, guards, pack_add_const]
    rw [show xs.length = (xs.map (· + H)).length by simp, pack_sub_const _ _ _ hmul]
    simp only [values, List.map_map, Function.comp_def]
  have hbound : ∀ u ∈ values, u < 2 ^ width := by
    intro u hu
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
    rw [width_double width hw]
    have h₁ := hx x h
    omega
  have htest (x : ℕ) (h : x < H) :
      (if (x + H - query).testBit (width - 1) then 0 else H) =
        if x < query then H else 0 := by
    by_cases hxq : x < query
    · have hlt : x + H - query < H := by omega
      simp [Nat.testBit_lt_two_pow hlt, hxq]
    · have he : x + H - query = 2 ^ (width - 1) + (x - query) := by omega
      have hlt : x - query < H := by omega
      rw [he, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      simp [hxq]
  dsimp only
  rw [hraw, show xs.length = values.length by simp [values],
    packed_isolate_guard width hw _ hbound]
  rw [show values = xs.map (fun u => u + H - query) by rfl, List.map_map]
  apply congrArg (pack width)
  exact List.map_congr_left fun x h => htest x (hx x h)

private def flagWord (width : ℕ) (flags : List Bool) : ℕ :=
  pack width (flags.map fun b => if b then 2 ^ (width - 1) else 0)

private theorem flagWord_bound (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    flagWord width flags < 2 ^ (width * flags.length) := by
  unfold flagWord
  have h : ∀ x ∈ flags.map (fun b => if b then 2 ^ (width - 1) else 0), x < 2 ^ width := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  simpa only [List.length_map] using pack_bound width _ h

private theorem flagWord_bit (width : ℕ) (hw : 0 < width) (flags : List Bool) (i j : ℕ)
    (hj : j < width) :
    (flagWord width flags).testBit (width * i + j) =
      ((flags[i]?.getD false) && (decide (j = width - 1))) := by
  unfold flagWord
  rw [pack_testBit]
  · cases hi : flags[i]? with
    | none => simp [List.getElem?_map, hi]
    | some b =>
      cases b <;> simp [List.getElem?_map, hi, Nat.testBit_two_pow, eq_comm]
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [highBit_lt width hw, Nat.two_pow_pos]
  · exact hj

/-- Interpret a word containing only field guards. Zero means that
all flags are clear. A positive answer identifies the last set flag. -/
theorem selectedRow_correct (width : ℕ) (hw : 0 < width) (flags : List Bool) :
    let k := selectedRow width (flagWord width flags)
    k ≤ flags.length ∧ (∀ i, flags[i]? = some true → i < k) ∧
      (0 < k → flags[k - 1]? = some true) := by
  let bits := flagWord width flags
  change selectedRow width bits ≤ flags.length ∧ (∀ i, flags[i]? = some true →
    i < selectedRow width bits) ∧ (0 < selectedRow width bits →
      flags[selectedRow width bits - 1]? = some true)
  by_cases hbits : bits = 0
  · have hk : selectedRow width bits = 0 := if_pos hbits
    rw [hk]
    refine ⟨Nat.zero_le _, ?_, by omega⟩
    intro i hi
    have hh := flagWord_bit width hw flags i (width - 1) (by omega)
    change bits.testBit (width * i + (width - 1)) = _ at hh
    simp [hbits, hi] at hh
  · let i := bits.log2 / width
    let j := bits.log2 % width
    have hj : j < width := Nat.mod_lt _ hw
    have hjoin : width * i + j = bits.log2 := by
      dsimp [i, j]
      rw [Nat.add_comm, Nat.mod_add_div]
    have hmsb := Nat.testBit_log2 hbits
    have hbit := flagWord_bit width hw flags i j hj
    rw [hjoin] at hbit
    change bits.testBit bits.log2 = _ at hbit
    rw [hmsb] at hbit
    have htrue : flags[i]? = some true := by
      cases h : flags[i]? with
      | none => simp [h] at hbit
      | some b =>
        cases b
        · simp [h] at hbit
        · rfl
    have hi : i < flags.length := by
      by_contra! hge
      rw [List.getElem?_eq_none hge] at htrue
      contradiction
    have hk : selectedRow width bits = i + 1 := by simp [selectedRow, hbits, i]
    rw [hk]
    refine ⟨hi, ?_, fun _ => by simpa using htrue⟩
    intro l hl
    by_contra! hli
    have hh := flagWord_bit width hw flags l (width - 1) (by omega)
    have hlt : bits.log2 < width * l + (width - 1) := by
      have hmul := Nat.mul_le_mul_left width hli
      rw [Nat.mul_succ] at hmul
      omega
    have habs : bits.testBit (width * l + (width - 1)) = false :=
      Nat.testBit_lt_two_pow (by
        have := (Nat.log2_lt hbits).mp hlt
        exact this)
    change bits.testBit _ = _ at hh
    simp [habs, hl] at hh

private theorem run_add {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  simp only [run, Function.iterate_add_apply, Nat.add_comm a b]

set_option maxHeartbeats 850000 in
private theorem finishRows_trace {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (P : Program) (base : ℕ) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask))
    (hpc : ∀ n, P[base + n]? = (finishRows base widthReg maskReg)[n]?) :
    let f := run junk P ω ⟨base, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  have h₀ : P[base]? = some (.bnz maskReg (base + 3)) := by
    have h := hpc 0
    rw [Nat.add_zero] at h
    exact h
  have h₁ : P[base + 1]? = some (.const 0 0) := hpc 1
  have h₂ : P[base + 2]? = some .halt := hpc 2
  have h₃ : P[base + 3]? = some (.msb 0 maskReg) := hpc 3
  have h₄ : P[base + 4]? = some (.bin .udiv 0 0 widthReg) := hpc 4
  have h₅ : P[base + 5]? = some (.const 7 1) := hpc 5
  have h₆ : P[base + 6]? = some (.bin .add 0 0 7) := hpc 6
  have h₇ : P[base + 7]? = some .halt := hpc 7
  by_cases h : mask = 0
  · simp [run, Function.iterate_succ_apply', step, h₀, h₁, h₂, h, hmMask, Mem.setReg,
      Function.update, selectedRow, Nat.add_assoc]
  · have hw0 : w ≠ 0 := hwords.ne'
    have hzero : (BitVec.ofNat w mask) ≠ 0 := by
      intro he
      have hz := congrArg BitVec.toNat he
      simp [Nat.mod_eq_of_lt hmask] at hz
      exact h hz
    have hzero' : BitVec.ofNat w mask ≠ BitVec.ofNat w 0 := hzero
    have hnmod : mask % 2 ^ w ≠ 0 := by rwa [Nat.mod_eq_of_lt hmask]
    have hmsb := (Nat.log2_lt h).mpr hmask
    have hfit : mask.log2 < 2 ^ w := hmsb.trans Nat.lt_two_pow_self
    have hdiv : mask.log2 / width < 2 ^ w := (Nat.div_le_self _ _).trans_lt hfit
    have hquot : BitVec.ofNat w mask.log2 / BitVec.ofNat w width =
        BitVec.ofNat w (mask.log2 / width) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
        Nat.mod_eq_of_lt hwidth, Nat.mod_eq_of_lt hdiv]
    have hsum : BitVec.ofNat w (mask.log2 / width) + 1 =
        BitVec.ofNat w (mask.log2 / width + 1) := by
      rw [BitVec.ofNat_add]
      rfl
    simp [run, Function.iterate_succ_apply', step, h₀, h₃, h₄, h₅, h₆, h₇, hmWidth, hmMask,
      hreg0, hzero, hzero', hnmod, hw0, Mem.setReg, Function.update, Nat.add_assoc, BinOp.eval, selectedRow, hquot,
      hsum, h, Nat.mod_eq_of_lt hmask]
    exact hsum

private theorem finishRows_correct {w : ℕ} (hwords : 0 < w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (pre : Program) (m : Mem w)
    (widthReg maskReg width mask : ℕ) (hreg0 : widthReg ≠ 0)
    (hwidth : width < 2 ^ w) (hmask : mask < 2 ^ w)
    (hmWidth : m.regs widthReg = .word (BitVec.ofNat w width))
    (hmMask : m.regs maskReg = .word (BitVec.ofNat w mask)) :
    let f := run junk (pre ++ finishRows pre.length widthReg maskReg) ω ⟨pre.length, m, .running⟩ 8
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (selectedRow width mask)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  apply finishRows_trace hwords junk ω _ pre.length m widthReg maskReg width mask
    hreg0 hwidth hmask hmWidth hmMask
  intro n
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private def matchFlags (query : ℕ) (bs cs : List ℕ) : List Bool :=
  bs.zipWith (fun b c => decide (rowMatches query b c)) cs

private def rankFlags (query : ℕ) (xs : List ℕ) : List Bool :=
  xs.map fun x => decide (x < query)

private theorem match_mask_flags (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let g := guards width bs.length
    let rep := ones width bs.length
    let e := ((query * rep) ^^^ pack width bs) &&& pack width cs
    (((e + g) - rep) ^^^ g) &&& g = flagWord width (matchFlags query bs cs) := by
  simpa [flagWord, matchFlags, List.map_zipWith] using match_mask width query bs cs hw hl hq hb hc

private theorem rank_mask_flags (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let g := guards width xs.length
    let rep := ones width xs.length
    ((((g + pack width xs) - query * rep) ^^^ g) &&& g) = flagWord width (rankFlags query xs) := by
  simpa [flagWord, rankFlags, List.map_map, Function.comp_def] using rank_mask width query xs hw hq hx

private theorem pack_full_word_bound (w width : ℕ) (xs : List ℕ)
    (hn : width * xs.length ≤ w) (hx : ∀ x ∈ xs, x < 2 ^ width) :
    pack width xs < 2 ^ w :=
  (pack_bound width xs hx).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)

theorem guard_ones (width count : ℕ) (hw : 0 < width) :
    ones width count ≤ guards width count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    change 2 ^ width * ones width n + 1 ≤ 2 ^ width * guards width n + 2 ^ (width - 1)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.two_pow_pos _)

private theorem lift_match_mask {w : ℕ} (width query : ℕ) (bs cs : List ℕ) (hw : 0 < width)
    (hfit : width * bs.length ≤ w)
    (hl : bs.length = cs.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ bs, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cs, c < 2 ^ (width - 1)) :
    let word := BitVec.ofNat w
    let g := word (guards width bs.length)
    let rep := word (ones width bs.length)
    let e := ((word query * rep) ^^^ word (pack width bs)) &&& word (pack width cs)
    (((e + g) - rep) ^^^ g) &&& g = word (flagWord width (matchFlags query bs cs)) := by
  have hg := guard_ones width bs.length hw
  have hrep : ones width bs.length < 2 ^ w := by
    apply pack_full_word_bound
    · simpa using hfit
    · intro a ha
      have ha' : a = 1 := (List.mem_replicate.mp ha).2
      rw [ha']
      exact Nat.one_lt_two_pow (by omega)
  dsimp only
  simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
    ← BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le _ _ hrep
      (hg.trans (Nat.le_add_left _ _))]
  exact congrArg (BitVec.ofNat w) (match_mask_flags width query bs cs hw hl hq hb hc)

private theorem lift_rank_mask {w : ℕ} (width query : ℕ) (xs : List ℕ) (hw : 0 < width)
    (hfit : width * xs.length ≤ w) (hq : query < 2 ^ (width - 1))
    (hx : ∀ x ∈ xs, x < 2 ^ (width - 1)) :
    let word := BitVec.ofNat w
    let g := word (guards width xs.length)
    let rep := word (ones width xs.length)
    ((((g + word (pack width xs)) - word query * rep) ^^^ g) &&& g) =
      word (flagWord width (rankFlags query xs)) := by
  let H := 2 ^ (width - 1)
  have hrep : query * ones width xs.length < 2 ^ w := by
    rw [← pack_replicate]
    apply pack_full_word_bound
    · simpa using hfit
    · intro a ha
      rw [(List.mem_replicate.mp ha).2]
      exact hq.trans (highBit_lt width hw)
  have hg : query * ones width xs.length ≤ guards width xs.length + pack width xs := by
    have he : guards width xs.length = H * ones width xs.length := pack_replicate _ _ _
    rw [he]
    exact (Nat.mul_le_mul_right _ hq.le).trans (Nat.le_add_right _ _)
  dsimp only
  simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
    ← BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le _ _ hrep hg]
  exact congrArg (BitVec.ofNat w) (rank_mask_flags width query xs hw hq hx)

private theorem filter_prefix_length {α : Type*} (p : α → Bool) (xs : List α) (k : ℕ)
    (hk : k ≤ xs.length)
    (h : ∀ i (hi : i < xs.length), p xs[i] = true ↔ i < k) :
    (xs.filter p).length = k := by
  induction xs generalizing k with
  | nil => exact (Nat.eq_zero_of_le_zero (by simpa using hk)).symm
  | cons x xs ih =>
    have hhead : p x = true ↔ 0 < k := h 0 (by simp)
    have htail (i : ℕ) (hi : i < xs.length) : p xs[i] = true ↔ i < k - 1 := by
      have hh := h (i + 1) (by simpa using hi)
      refine hh.trans ?_
      omega
    cases k with
    | zero =>
      have hf : p x = false := Bool.eq_false_iff.mpr (fun ht => by have := hhead.mp ht; omega)
      simp [hf, ih 0 (Nat.zero_le _) htail]
    | succ k =>
      have ht : p x = true := hhead.mpr (Nat.zero_lt_succ _)
      have hlen : k ≤ xs.length := by simpa using hk
      simp [ht, ih k hlen (by simpa using htail)]

private theorem selectedRank_correct (width query : ℕ) (hw : 0 < width) (xs : List ℕ)
    (hs : xs.Pairwise (· ≤ ·)) :
    selectedRow width (flagWord width (rankFlags query xs)) =
      (xs.filter fun x => decide (x < query)).length := by
  let flags := rankFlags query xs
  let k := selectedRow width (flagWord width flags)
  have hlen : flags.length = xs.length := by simp [flags, rankFlags]
  obtain ⟨hle, hpref, hlast⟩ := selectedRow_correct width hw flags
  change k ≤ flags.length at hle
  change ∀ i, flags[i]? = some true → i < k at hpref
  change 0 < k → flags[k - 1]? = some true at hlast
  have hkl : k ≤ xs.length := hlen ▸ hle
  have hiff (i : ℕ) (hi : i < xs.length) : flags[i]? = some true ↔ xs[i] < query := by
    simp [flags, rankFlags, List.getElem?_map, List.getElem?_eq_getElem hi]
  symm
  apply filter_prefix_length _ _ _ hkl
  intro i hi
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => hpref i ((hiff i hi).mpr h)
  · intro hki
    have hkpos : 0 < k := by omega
    have hlastValid : k - 1 < xs.length := by omega
    have hlastKey := (hiff (k - 1) hlastValid).mp (hlast hkpos)
    by_cases hil : i = k - 1
    · subst i
      exact hlastKey
    · have hi' : i < k - 1 := by omega
      have hordered := (List.pairwise_iff_getElem.mp hs) i (k - 1) hi hlastValid hi'
      exact hordered.trans_lt hlastKey

set_option maxHeartbeats 1000000 in
/-- The actual instruction trace computes the strict rank in a sorted
packed array, including empty arrays and repeated field values. -/
theorem rankRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (xs : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * xs.length ≤ w)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1))
    (hs : xs.Pairwise (· ≤ ·)) :
    let start := ((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width xs)))).setReg 2
      (.word (BitVec.ofNat w (ones width xs.length)))).setReg 3
      (.word (BitVec.ofNat w (guards width xs.length)))).setReg 4
      (.word (BitVec.ofNat w width))
    let f := run junk rankRows ω ⟨0, start, .running⟩ 13
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (xs.filter fun key =>
      decide (key < query)).length) ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro start f
  let word := BitVec.ofNat w
  let g := word (guards width xs.length)
  let rep := word (ones width xs.length)
  let xpack := word (pack width xs)
  let mask := flagWord width (rankFlags query xs)
  let prefixResult := (start.setReg 6 (.word (word query * rep))).setReg 7 (.word (g + xpack))
  let ready := prefixResult.setReg 6 (.word (word mask))
  have hconv : ((((g + xpack) - word query * rep) ^^^ g) &&& g) = word mask :=
    lift_rank_mask width query xs hw hfit hq hx
  have hbefore : run junk rankRows ω ⟨0, start, .running⟩ 5 = ⟨5, ready, .running⟩ := by
    dsimp only [word, g, rep, xpack] at hconv
    simp [run, Function.iterate_succ_apply', step, rankRows, rankRowsBody, ready, prefixResult, start, word, g, rep, xpack,
      Mem.setReg, Function.update, BinOp.eval, hconv]
  have hwidth : width < 2 ^ w := hword.trans_lt Nat.lt_two_pow_self
  have hmask : mask < 2 ^ w := by
    have hb := flagWord_bound width hw (rankFlags query xs)
    simp only [rankFlags, List.length_map] at hb
    exact hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfit)
  have hregwidth : ready.regs 4 = .word (word width) := by
    simp [ready, prefixResult, start, word, g, rep, xpack, Mem.setReg, Function.update]
  have hregmask : ready.regs 6 = .word (word mask) := by simp [ready, prefixResult, Mem.setReg, Function.update]
  have hfinish := finishRows_correct (hw.trans_le hword) junk ω rankRowsBody ready 4 6 width mask
    (by decide) hwidth hmask hregwidth hregmask
  have hs' : selectedRow width mask = (xs.filter fun key => decide (key < query)).length :=
    selectedRank_correct width query hw xs hs
  have hf : f = run junk (rankRowsBody ++ finishRows rankRowsBody.length 4 6) ω
      ⟨rankRowsBody.length, ready, .running⟩ 8 := by
    change run junk rankRows ω ⟨0, start, .running⟩ 13 = _
    rw [show 13 = 5 + 8 by decide, run_add, hbefore]
    rfl
  rw [hf]
  exact ⟨hfinish.1, hfinish.2.1.trans (congrArg (fun x => Val.word (word x)) hs'),
    hfinish.2.2.1, hfinish.2.2.2.1, hfinish.2.2.2.2⟩

private theorem matchFlag_iff (query : ℕ) (bs cs : List ℕ) (i : ℕ) :
    (matchFlags query bs cs)[i]? = some true ↔ rowMatchesAt query bs cs i := by
  unfold matchFlags rowMatchesAt
  rw [List.getElem?_zipWith_eq_some]
  constructor
  · rintro ⟨b, c, hb, hc, he⟩
    exact ⟨b, c, hb, hc, of_decide_eq_true he⟩
  · rintro ⟨b, c, hb, hc, h⟩
    exact ⟨b, c, hb, hc, decide_eq_true h⟩

set_option maxHeartbeats 1100000 in
/-- Match all stored rows in one word. If the row masks encode the
paths of a compressed binary trie, this supplies its matching query.
The program also handles tables with zero or several matching rows. -/
theorem matchRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (branches cares : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * branches.length ≤ w)
    (hl : branches.length = cares.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ branches, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cares, c < 2 ^ (width - 1)) :
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width branches)))).setReg 2
      (.word (BitVec.ofNat w (pack width cares)))).setReg 3
      (.word (BitVec.ofNat w (ones width branches.length)))).setReg 4
      (.word (BitVec.ofNat w (guards width branches.length)))).setReg 5
      (.word (BitVec.ofNat w width))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ branches.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt query branches cares i → i < k) ∧
        (0 < k → rowMatchesAt query branches cares (k - 1)) := by
  intro start f
  let word := BitVec.ofNat w
  let g := word (guards width branches.length)
  let rep := word (ones width branches.length)
  let bpack := word (pack width branches)
  let cpack := word (pack width cares)
  let flags := matchFlags query branches cares
  let mask := flagWord width flags
  let ready := start.setReg 6 (.word (word mask))
  have hconv : (((((word query * rep ^^^ bpack) &&& cpack) + g) - rep) ^^^ g) &&& g = word mask :=
    lift_match_mask width query branches cares hw hfit hl hq hb hc
  have hbefore : run junk matchRows ω ⟨0, start, .running⟩ 7 = ⟨7, ready, .running⟩ := by
    dsimp only [word, g, rep, bpack, cpack] at hconv
    simp [run, Function.iterate_succ_apply', step, matchRows, matchRowsBody, ready, start, word, g, rep, bpack, cpack,
      Mem.setReg, Function.update, BinOp.eval, hconv]
  have hwidth : width < 2 ^ w := hword.trans_lt Nat.lt_two_pow_self
  have hflen : flags.length = branches.length := by simp [flags, matchFlags, hl]
  have hmask : mask < 2 ^ w := by
    have hm := flagWord_bound width hw flags
    rw [hflen] at hm
    exact hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfit)
  have hregwidth : ready.regs 5 = .word (word width) := by
    simp [ready, start, word, g, rep, bpack, cpack, Mem.setReg, Function.update]
  have hregmask : ready.regs 6 = .word (word mask) := by simp [ready, Mem.setReg, Function.update]
  have hfinish := finishRows_correct (hw.trans_le hword) junk ω matchRowsBody ready 5 6 width mask
    (by decide) hwidth hmask hregwidth hregmask
  obtain ⟨hsize, hmax, hchosen⟩ := selectedRow_correct width hw flags
  have hf : f = run junk (matchRowsBody ++ finishRows matchRowsBody.length 5 6) ω
      ⟨matchRowsBody.length, ready, .running⟩ 8 := by
    change run junk matchRows ω ⟨0, start, .running⟩ 15 = _
    rw [show 15 = 7 + 8 by decide, run_add, hbefore]
    rfl
  rw [hf]
  refine ⟨hfinish.1, hfinish.2.2.1, hfinish.2.2.2.1, hfinish.2.2.2.2,
    selectedRow width mask, hflen ▸ hsize, hfinish.2.1, ?_, ?_⟩
  · intro i h
    exact hmax i ((matchFlag_iff query branches cares i).mpr h)
  · intro h
    exact (matchFlag_iff query branches cares (selectedRow width mask - 1)).mp (hchosen h)

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_append (r : ℕ) (a b : List ℕ) :
    pack r (a ++ b) = 2 ^ (r * a.length) * pack r b + pack r a := by
  induction a with
  | nil => simp [pack]
  | cons x a ih =>
    simp only [List.cons_append, List.length_cons, pack, ih, Nat.mul_succ, pow_add]
    ring

theorem pack_split (r : ℕ) (a b : List ℕ) (ha : ∀ x ∈ a, x < 2 ^ r) :
    (pack r (a ++ b) &&& (2 ^ (r * a.length) - 1)) = pack r a ∧
    pack r (a ++ b) >>> (r * a.length) = pack r b := by
  have hsmall := pack_bound r a ha
  constructor
  · rw [Nat.and_two_pow_sub_one_eq_mod, pack_append, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hsmall]
  · rw [Nat.shiftRight_eq_div_pow, pack_append, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hsmall, Nat.add_zero]

/-- Insert one digit at a known position, shifting the fields above it up. -/
theorem pack_insert (r : ℕ) (a b : List ℕ) (x : ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) :
    let p := r * a.length
    let word := pack r (a ++ b)
    ((((word >>> p) <<< r) + x) <<< p) + (word &&& (2 ^ p - 1)) =
      pack r (a ++ x :: b) := by
  obtain ⟨hlo, hhi⟩ := pack_split r a b ha
  dsimp only
  rw [hlo, hhi, pack_append, pack]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Erase one digit by rejoining the same lower fields with the shifted suffix. -/
theorem pack_erase (r : ℕ) (a b : List ℕ) (x : ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) :
    let p := r * a.length
    let word := pack r (a ++ x :: b)
    ((word >>> (p + r)) <<< p) + (word &&& (2 ^ p - 1)) =
      pack r (a ++ b) := by
  obtain ⟨hlo, hhi⟩ := pack_split r a (x :: b) ha
  have hh : pack r (x :: b) >>> r = pack r b := by
    rw [pack, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hx, Nat.add_zero]
  dsimp only
  rw [hlo, Nat.shiftRight_add, hhi, hh, pack_append]
  simp only [Nat.shiftLeft_eq]
  ring

/-- Skip one field at the split and rejoin the suffix with the prefix.
Input registers hold the packed word, split bit, and width. -/
def erasePackedRow : Program :=
  [.const 4 1, .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .add 6 1 2, .bin .shr 6 0 6, .bin .shl 6 6 1, .bin .add 0 6 5, .halt]

theorem word_shl (w x k : ℕ) (hk : k < 2 ^ w) :
    BitVec.ofNat w x <<< (BitVec.ofNat w k).toNat = BitVec.ofNat w (x <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem word_shr (w x k : ℕ) (hx : x < 2 ^ w) (hk : k < 2 ^ w) :
    BitVec.ofNat w x >>> (BitVec.ofNat w k).toNat = BitVec.ofNat w (x >>> k) := by
  have hshr : x >>> k < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hshr]

theorem word_mask (w p : ℕ) (hw : 0 < w) (hp : p < 2 ^ w) :
    (BitVec.ofNat w 1 <<< (BitVec.ofNat w p).toNat) - BitVec.ofNat w 1 =
      BitVec.ofNat w (2 ^ p - 1) := by
  rw [word_shl w 1 p hp, Nat.shiftLeft_eq, Nat.one_mul,
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.two_pow_pos p)]

set_option maxHeartbeats 850000 in
theorem insertPackedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r : ℕ) (a b : List ℕ) (x : ℕ) (hr : 0 < r)
    (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hb : ∀ y ∈ b, y < 2 ^ r) :
    let p := r * a.length
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W (pack r (a ++ b))))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))).setReg 3 (.word (W x))
    let f := run junk insertPackedRow ω ⟨0, start, .running⟩ 10
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ x :: b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  rw [hd] at hfit
  have hw : 0 < w := by omega
  have hp : p < 2 ^ w := (show p ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hrw : r < 2 ^ w := (show r ≤ w by omega).trans_lt Nat.lt_two_pow_self
  let orig := pack r (a ++ b)
  have hmem : ∀ y ∈ a ++ b, y < 2 ^ r := by
    intro y hy
    exact (List.mem_append.mp hy).elim (ha y) (hb y)
  have hsize : r * (a ++ b).length ≤ w := by
    simp only [List.length_append, Nat.mul_add]
    change p + r * b.length ≤ w
    omega
  have horig : orig < 2 ^ w := (pack_bound r _ hmem).trans_le
    (Nat.pow_le_pow_right (by decide) hsize)
  let lo := W (orig &&& (2 ^ p - 1))
  let suffix := W (orig >>> p)
  let moved := W ((orig >>> p) <<< r)
  let filled := W (((orig >>> p) <<< r) + x)
  let placed := W ((((orig >>> p) <<< r) + x) <<< p)
  have hresult : placed + lo = W (pack r (a ++ x :: b)) := by
    simpa only [placed, lo, W, ← BitVec.ofNat_add] using
      congrArg (BitVec.ofNat w) (pack_insert r a b x ha)
  have hlow : W orig &&& W (2 ^ p - 1) = lo := BitVec.ofNat_and.symm
  have hsuffix : W orig >>> (W p).toNat = suffix := word_shr w orig p horig hp
  have hmoved : suffix <<< (W r).toNat = moved := word_shl w (orig >>> p) r hrw
  have hfilled : moved + W x = filled := (BitVec.ofNat_add _ _).symm
  have hplaced : filled <<< (W p).toNat = placed := word_shl w _ p hp
  have hmask : (W 1 <<< (W p).toNat) - W 1 = W (2 ^ p - 1) := word_mask w p hw hp
  dsimp only [W, orig] at hmask hlow hsuffix hmoved hfilled hplaced hresult
  simp [f, start, W,
    run, Function.iterate_succ_apply', insertPackedRow, step, Mem.setReg, Function.update,
    BinOp.eval, -BitVec.toNat_ofNat, -BitVec.shiftLeft_add_distrib, hmask, hlow,
    hsuffix, hmoved, hfilled, hplaced, hresult]

set_option maxHeartbeats 850000 in
theorem erasePackedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r : ℕ) (a b : List ℕ) (x : ℕ) (hr : 0 < r)
    (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) (hb : ∀ y ∈ b, y < 2 ^ r) :
    let p := r * a.length
    let W := BitVec.ofNat w
    let start := ((m.setReg 0 (.word (W (pack r (a ++ x :: b))))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))
    let f := run junk erasePackedRow ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  have hsize : p + r ≤ w := by omega
  have hw : 0 < w := by omega
  have hp : p < 2 ^ w := (show p ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hpr : p + r < 2 ^ w := hsize.trans_lt Nat.lt_two_pow_self
  let orig := pack r (a ++ x :: b)
  have hmem : ∀ y ∈ a ++ x :: b, y < 2 ^ r := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ha y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hb y hy
  have horig : orig < 2 ^ w := (pack_bound r _ hmem).trans_le
    (Nat.pow_le_pow_right (by decide) hfit)
  let lo := W (orig &&& (2 ^ p - 1))
  let suffix := W (orig >>> (p + r))
  let placed := W ((orig >>> (p + r)) <<< p)
  have hresult : placed + lo = W (pack r (a ++ b)) := by
    simpa only [placed, lo, W, ← BitVec.ofNat_add] using
      congrArg (BitVec.ofNat w) (pack_erase r a b x ha hx)
  have hlow : W orig &&& W (2 ^ p - 1) = lo := BitVec.ofNat_and.symm
  have hsum : W p + W r = W (p + r) := (BitVec.ofNat_add _ _).symm
  have hsuffix : W orig >>> (W (p + r)).toNat = suffix := word_shr w orig (p + r) horig hpr
  have hplaced : suffix <<< (W p).toNat = placed := word_shl w _ p hp
  have hmask : (W 1 <<< (W p).toNat) - W 1 = W (2 ^ p - 1) := word_mask w p hw hp
  dsimp only [W, orig] at hmask hlow hsum hsuffix hplaced hresult
  simp [f, start, W,
    run, Function.iterate_succ_apply', erasePackedRow, step, Mem.setReg, Function.update,
    BinOp.eval, -BitVec.toNat_ofNat, hmask, hlow, hsum, hsuffix, hplaced, hresult]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem pack_read_field (r x : ℕ) (a b : List ℕ)
    (ha : ∀ y ∈ a, y < 2 ^ r) (hx : x < 2 ^ r) :
    (pack r (a ++ x :: b) >>> (r * a.length)) &&& (2 ^ r - 1) = x := by
  rw [(pack_split r a (x :: b) ha).2, pack, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private theorem pack_zeros_replacement (r n : ℕ) : pack r (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, pack, ih, Nat.mul_zero, Nat.zero_add]

private theorem zip_xor_zeros (xs : List ℕ) :
    xs.zipWith (· ^^^ ·) (List.replicate xs.length 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_zero, ih]

/-- The xor of the old field and its replacement changes exactly the
selected field when shifted back into its position. -/
theorem pack_xor_replace (r x y : ℕ) (a b : List ℕ) (hr : 0 < r)
    (ha : ∀ v ∈ a, v < 2 ^ r) (hb : ∀ v ∈ b, v < 2 ^ r) (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    pack r (a ++ x :: b) ^^^ ((x ^^^ y) <<< (r * a.length)) = pack r (a ++ y :: b) := by
  let tmp := List.replicate a.length 0 ++ (x ^^^ y) :: List.replicate b.length 0
  have htmp : pack r tmp = (x ^^^ y) <<< (r * a.length) := by
    simp [tmp, pack_append, pack_zeros_replacement, pack, Nat.shiftLeft_eq, Nat.mul_comm]
  have hxs : ∀ v ∈ a ++ x :: b, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha _ hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      · exact hb _ hv
  have ht : ∀ v ∈ tmp, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rw [(List.mem_replicate.mp hv).2]
      exact Nat.two_pow_pos _
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.xor_lt_two_pow hx hy
      · rw [(List.mem_replicate.mp hv).2]
        exact Nat.two_pow_pos _
  rw [← htmp, pack_xor _ hr _ _ (by simp [tmp]) hxs ht]
  apply congrArg (pack r)
  change (a ++ x :: b).zipWith (· ^^^ ·)
    (List.replicate a.length 0 ++ (x ^^^ y) :: List.replicate b.length 0) = a ++ y :: b
  rw [List.zipWith_append (by simp), zip_xor_zeros, List.zipWith_cons_cons,
    zip_xor_zeros, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Overwrite one packed field. The input registers contain the word,
the field's bit offset, its width, and its replacement digit. -/
def replacePackedField : Program :=
  [.const 4 1, .bin .shl 5 4 2, .bin .sub 5 5 4,
   .bin .shr 6 0 1, .bin .and 6 6 5, .bin .xor 6 6 3,
   .bin .shl 6 6 1, .bin .xor 0 0 6, .halt]

set_option maxHeartbeats 900000 in
theorem replacePackedField_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r x y : ℕ) (a b : List ℕ) (hr : 0 < r) (hfit : r * (a ++ x :: b).length ≤ w)
    (ha : ∀ v ∈ a, v < 2 ^ r) (hb : ∀ v ∈ b, v < 2 ^ r) (hx : x < 2 ^ r) (hy : y < 2 ^ r) :
    let p := r * a.length
    let input := pack r (a ++ x :: b)
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W input))).setReg 1 (.word (W p))).setReg 2
      (.word (W r))).setReg 3 (.word (W y))
    let f := run junk replacePackedField ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack r (a ++ y :: b))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro p input W start f
  have hd : r * (a ++ x :: b).length = p + r + r * b.length := by
    simp only [p, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega
  have hw : 0 < w := by rw [hd] at hfit; omega
  have hw_r : r < 2 ^ w := (show r ≤ w by rw [hd] at hfit; omega).trans_lt Nat.lt_two_pow_self
  have hw_p : p < 2 ^ w := (show p ≤ w by rw [hd] at hfit; omega).trans_lt Nat.lt_two_pow_self
  have hxs : ∀ v ∈ a ++ x :: b, v < 2 ^ r := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ha _ hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hx
      · exact hb _ hv
  have hinput : input < 2 ^ w :=
    (pack_bound r _ hxs).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hmask : (1#w <<< (W r).toNat) - 1#w = W (2 ^ r - 1) := word_mask w r hw hw_r
  have hs : W input >>> (W p).toNat = W (input >>> p) := word_shr w input p hinput hw_p
  have hrx : W (input >>> p) &&& W (2 ^ r - 1) = W x := by
    dsimp only [W]
    rw [← BitVec.ofNat_and]
    exact congrArg W (pack_read_field r x a b ha hx)
  have hxy : W x ^^^ W y = W (x ^^^ y) := BitVec.ofNat_xor.symm
  have hshift : W (x ^^^ y) <<< (W p).toNat = W ((x ^^^ y) <<< p) := word_shl w _ p hw_p
  have hout : W input ^^^ W ((x ^^^ y) <<< p) = W (pack r (a ++ y :: b)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_xor]
    exact congrArg W (pack_xor_replace r x y a b hr ha hb hx hy)
  dsimp only [W] at hmask hs hrx hxy hshift hout
  simp [f, start, W, run, Function.iterate_succ_apply', replacePackedField, step, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor, -BitVec.ofNat_pow,
    hmask, hs, hrx, hxy, hshift, hout]

end DynStrings.Supplement.FusionFields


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
theorem block_direction {keys : Finset ℕ} {query y z : ℕ}
    (hy : Matches keys query y) (hz : z ∈ keys) (hneq : query ≠ y)
    (hpr : agreeAbove y z (branchBit query y)) :
    y.testBit (branchBit query y) = z.testBit (branchBit query y) := by
  by_contra hbit
  have he : y ≠ z := fun he => hbit (he ▸ rfl)
  have hbranch := branchBit_eq hpr hbit
  exact differ_at_branch hneq (hbranch ▸ hy.2 z hz he.symm)

/-- Restricting a row's branch tests to positions above the pivot
recognizes exactly the keys in the selected prefix block. -/
theorem agreesAbove_iff_cared_bits {keys : Finset ℕ} {first key pivot : ℕ}
    (hf : first ∈ keys) (hk : key ∈ keys) :
    agreeAbove first key pivot ↔
      ∀ bit, pivot < bit → Cares keys key bit → first.testBit bit = key.testBit bit := by
  constructor
  · exact fun h bit hbit _ => h bit hbit
  · intro h bit hbit
    by_cases hb : branchBit first key < bit
    · exact agree_above_branch first key bit hb
    · by_cases he : first = key
      · rw [he]
      · have hbranch : pivot < branchBit first key :=
          hbit.trans_le (Nat.le_of_not_gt hb)
        have hcare : Cares keys key (branchBit first key) :=
          ⟨first, hf, he, branchBit_symm key first⟩
        exact (differ_at_branch he (h _ hbranch hcare)).elim

/-- In the selected prefix block every old row leaves the new branching
position uncared-for. A selective care-bit insertion can therefore XOR
the bitmask without clearing an old test. -/
theorem old_block_care_clear {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hne : query ≠ first)
    (hprefix : agreeAbove first key (branchBit query first))
    (hk : key ∈ keys) : ¬ Cares keys key (branchBit query first) := by
  rintro ⟨other, ho, hne', hbranch⟩
  have hother := hprefix.trans (hbranch ▸ agree_above_branch key other)
  have hb := (block_direction hfirst hk hne hprefix).symm.trans
    (block_direction hfirst ho hne hother)
  exact differ_at_branch (Ne.symm hne') (hbranch.symm ▸ hb)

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


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem project_bit (positions : List ℕ) (bit : ℕ → Bool) (j : ℕ) :
    (project positions bit).testBit j = (positions[j]?.map bit).getD false := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  have h := pack_testBit 1 (positions.map fun i => if bit i then 1 else 0) hbound j 0 (by decide)
  simp only [Nat.one_mul, Nat.add_zero] at h
  unfold project
  rw [h, List.getElem?_map]
  cases hp : positions[j]? with
  | none => simp
  | some i =>
    cases hi : bit i <;> simp [hi]

theorem project_bound (positions : List ℕ) (bit : ℕ → Bool) :
    project positions bit < 2 ^ positions.length := by
  have hbound : ∀ b ∈ positions.map (fun i => if bit i then 1 else 0), b < 2 ^ (1 : ℕ) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    split <;> decide
  simpa only [project, one_mul, List.length_map] using pack_bound 1 _ hbound

theorem rowMatches_iff (query branch care : ℕ) :
    rowMatches query branch care ↔
      ∀ i, care.testBit i = true → query.testBit i = branch.testBit i := by
  constructor
  · intro hm i hi
    have h := congrArg (fun u : ℕ => u.testBit i) hm
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, hi, Bool.and_true] at h
    cases hq : query.testBit i <;> cases hb : branch.testBit i <;> simp_all
  · intro hm
    unfold rowMatches
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hc : care.testBit i
    · simp
    · rw [hm _ hc]
      cases branch.testBit i <;> rfl

open Classical in
/-- Only columns that can be tested by some row need to survive
compression. Extra columns and reordered columns are also valid. -/
theorem project_rowMatches {keys : Finset ℕ} {query key : ℕ} {positions : List ℕ}
    (hcols : ∀ i, Cares keys key i → i ∈ positions) :
    rowMatches (project positions query.testBit) (project positions key.testBit)
      (project positions fun i => decide (Cares keys key i)) ↔
      ∀ i, Cares keys key i → query.testBit i = key.testBit i := by
  rw [rowMatches_iff]
  constructor
  · intro h i hi
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hcols i hi)
    have hj' : positions[j]? = some i := (List.getElem?_eq_getElem hj).trans (congrArg some he)
    have hr := h j (by simpa [project_bit, hj'] using hi)
    simpa [project_bit, hj'] using hr
  · intro h j hj
    simp only [project_bit] at hj ⊢
    cases he : positions[j]? with
    | none => simp [he] at hj
    | some i =>
      simp [he] at hj ⊢
      exact h i hj

open Classical in
theorem projected_key_match {keys : Finset ℕ} {query key : ℕ} {columns : List ℕ}
    (hc : Covers keys columns) (hk : key ∈ keys) :
    rowMatches (project columns query.testBit) (project columns key.testBit)
      (project columns fun j => decide (Cares keys key j)) ↔ Matches keys query key := by
  rw [project_rowMatches (hc key hk)]
  constructor
  · intro h
    exact ⟨hk, fun z hz hne => h _ ⟨z, hz, hne, rfl⟩⟩
  · intro h i hi
    obtain ⟨z, hz, hne, rfl⟩ := hi
    exact h.2 z hz hne

open Classical in
/-- The prefix block can be marked with one wildcard comparison after
masking out the columns at or below the pivot. -/
theorem project_prefix_match {keys : Finset ℕ} {first key pivot : ℕ} {columns : List ℕ}
    (hc : Covers keys columns) (hf : first ∈ keys) (hk : key ∈ keys) :
    rowMatches (project columns first.testBit) (project columns key.testBit)
        (project columns (fun i => decide (Cares keys key i)) &&&
          project columns (fun i => decide (pivot < i))) ↔
      agreeAbove first key pivot := by
  rw [rowMatches_iff, agreesAbove_iff_cared_bits hf hk]
  constructor
  · intro h bit hbit hcare
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hc key hk bit hcare)
    have hi' : columns[i]? = some bit :=
      (List.getElem?_eq_getElem hi).trans (congrArg some he)
    have hb : ((project columns (fun j => decide (Cares keys key j)) &&&
        project columns (fun j => decide (pivot < j))).testBit i) = true := by
      simp [Nat.testBit_and, project_bit, hi', hbit, hcare]
    simpa [project_bit, hi'] using h i hb
  · intro h i hi
    simp only [Nat.testBit_and, project_bit] at hi ⊢
    cases he : columns[i]? with
    | none => simp [he] at hi
    | some bit =>
      simp [he] at hi ⊢
      exact h bit hi.2 hi.1

set_option maxHeartbeats 950000 in
open Classical in
/-- The packed matching routine on projected rows returns a key that
follows the query's compressed-trie path. The stored key list may be
in any order. This contract assumes the query projection as input. -/
theorem match_projected_keys {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys columns : List ℕ) (query : ℕ) (hkeys : keys ≠ [])
    (hcols : Covers keys.toFinset columns)
    (hwidth : columns.length + 1 ≤ w) (hfit : (columns.length + 1) * keys.length ≤ w) :
    let r := columns.length + 1
    let q := project columns query.testBit
    let branches := keys.map (fun key => project columns key.testBit)
    let cares := keys.map (fun key => project columns fun i => decide (Cares keys.toFinset key i))
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w q))).setReg 1
      (.word (BitVec.ofNat w (pack r branches)))).setReg 2
      (.word (BitVec.ofNat w (pack r cares)))).setReg 3
      (.word (BitVec.ofNat w (ones r keys.length)))).setReg 4
      (.word (BitVec.ofNat w (guards r keys.length)))).setReg 5 (.word (BitVec.ofNat w r))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ (i : ℕ) (hi : i < keys.length), f.mem.regs 0 = .word (BitVec.ofNat w (i + 1)) ∧
        Matches keys.toFinset query keys[i] := by
  intro r q bs cs start f
  have hbs : bs.length = keys.length := by simp [bs]
  have hcs : cs.length = keys.length := by simp [cs]
  have hb : ∀ b ∈ bs, b < 2 ^ (r - 1) := by
    intro b h
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    simpa [r] using project_bound columns key.testBit
  have hc : ∀ c ∈ cs, c < 2 ^ (r - 1) := by
    intro c h
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    simpa [r] using project_bound columns (fun i => decide (Cares keys.toFinset key i))
  have hq : q < 2 ^ (r - 1) := by simpa [r, q] using project_bound columns query.testBit
  have hrow (i : ℕ) (hi : i < keys.length) :
      rowMatchesAt q bs cs i ↔ Matches keys.toFinset query keys[i] := by
    have hk : keys[i] ∈ keys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    have he := projected_key_match (query := query) hcols hk
    have hb' : bs[i]? = some (project columns keys[i].testBit) := by
      simp only [bs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hc' : cs[i]? = some (project columns fun j => decide (Cares keys.toFinset keys[i] j)) := by
      simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    rw [rowMatchesAt, hb', hc']
    constructor
    · rintro ⟨b, c, hbk, hck, h⟩
      have eb := Option.some.inj hbk
      have ec := Option.some.inj hck
      exact he.mp (eb.symm ▸ ec.symm ▸ h)
    · intro h
      exact ⟨_, _, rfl, rfl, he.mpr h⟩
  have hrap : 0 < r := by dsimp [r]; omega
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ bs.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt q bs cs i → i < k) ∧
        (0 < k → rowMatchesAt q bs cs (k - 1)) := by
    simpa only [f, start, hbs] using
      matchRows_correct junk ω m r q bs cs hrap hwidth (by simpa only [hbs] using hfit)
        (hbs.trans hcs.symm) hq hb hc
  obtain ⟨hh, hs, hn, hc', k, hk, hout, hmax, hfound⟩ := hspec
  have hkbound : k ≤ keys.length := hbs ▸ hk
  have hnonempty : keys.toFinset.Nonempty := by
    have hp : 0 < keys.length := List.length_pos_iff.mpr hkeys
    exact ⟨keys[0], List.mem_toFinset.mpr (List.getElem_mem hp)⟩
  obtain ⟨key, hm⟩ := exists_match keys.toFinset hnonempty query
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm.1)
  have hmi : Matches keys.toFinset query keys[i] := by simpa only [he] using hm
  have hik := hmax i ((hrow i hi).mpr hmi)
  have hkp : 0 < k := (Nat.zero_le i).trans_lt hik
  have hkidx : k - 1 < keys.length := (Nat.sub_lt hkp Nat.one_pos).trans_le hkbound
  have heq : k = k - 1 + 1 := (Nat.sub_add_cancel hkp).symm
  have hout' := congrArg (BitVec.ofNat w) heq
  exact ⟨hh, hs, hn, hc', k - 1, hkidx, hout.trans (congrArg Val.word hout'),
    (hrow _ hkidx).mp (hfound hkp)⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem pack_mul_map (width factor : ℕ) (xs : List ℕ) :
    factor * pack width xs = pack width (xs.map (factor * ·)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack, List.map_cons, ← ih]
    ring

private theorem scatter_product_bound (width offset x : ℕ) (hfit : 2 * offset ≤ width)
    (hx : x < 2 ^ offset) (p : ℕ) : x * 2 ^ (offset - p) < 2 ^ width := by
  calc
    x * 2 ^ (offset - p) < 2 ^ offset * 2 ^ (offset - p) :=
      Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ (offset + (offset - p)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)

/-- The first multiplication of the final reordering step. Every selected
input bit is moved into the low position of its own wide guard field. -/
def scatterBits (width offset x : ℕ) (positions : List ℕ) : ℕ :=
  ((x * pack width (positions.map fun p => 2 ^ (offset - p))) >>> offset) &&&
    ones width positions.length

/-- The scattered word is a fieldwise representation of the selected bits,
in exactly the order given by the positions list. -/
theorem scatterBits_correct (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    scatterBits width offset x positions =
      pack width (positions.map fun p => if x.testBit p then 1 else 0) := by
  let multipliers := positions.map (fun p => 2 ^ (offset - p))
  let products := positions.map (fun p => x * 2 ^ (offset - p))
  let bits := positions.map (fun p => if x.testBit p then 1 else 0)
  have hmul : x * pack width multipliers = pack width products := by
    simp only [pack_mul_map, multipliers, products, List.map_map, Function.comp_def]
  have hproducts : ∀ a ∈ products, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact scatter_product_bound width offset x hfit hx p
  have hbits : ∀ a ∈ bits, a < 2 ^ width := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have h : 1 < 2 ^ width := Nat.one_lt_two_pow (by omega)
    split <;> omega
  have hones : ∀ a ∈ List.replicate positions.length 1, a < 2 ^ width := by
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact Nat.one_lt_two_pow (by omega)
  change ((x * pack width multipliers) >>> offset) &&& ones width positions.length =
    pack width bits
  rw [hmul]
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ (by omega)
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  have maskBit : (ones width positions.length).testBit (width * j + t) =
      ((List.replicate positions.length 1)[j]?.getD 0).testBit t :=
    pack_testBit width _ hones j t ht
  rw [hi, Nat.testBit_and, maskBit, pack_testBit _ _ hbits j t ht,
    List.getElem?_replicate]
  by_cases hj : j < positions.length
  · simp only [if_pos hj, Option.getD_some, bits, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some]
    by_cases ht0 : t = 0
    · rw [ht0, Nat.add_zero, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight]
      rw [Nat.add_comm offset, pack_testBit width products hproducts j offset hoffset]
      simp only [products, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        Option.getD_some]
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have hp := hpositions _ (List.getElem_mem hj)
      have hsub : offset - (offset - positions[j]) = positions[j] := by omega
      have hle : offset - positions[j] ≤ offset := Nat.sub_le _ _
      simp only [hle, decide_true, Bool.true_and, hsub]
      cases x.testBit positions[j] <;> rfl
    · have h0 : Nat.testBit 1 t = false := by
        exact Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht0)
      rw [h0, Bool.and_false]
      cases x.testBit positions[j] <;> simp [h0]
  · simp [hj, bits]

/-- The registers contain the packed input, the packed multiplier, the
target bit offset, and the repeated low-bit mask. -/
def scatterPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem scatterPackedBits_eval (w width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let W := BitVec.ofNat w
    let factor := pack width (positions.map fun p => 2 ^ (offset - p))
    ((W x * W factor) >>> (W offset).toNat) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
  intro W factor
  have hfactor : factor = pack width (positions.map fun p => 2 ^ (offset - p)) := rfl
  have hprod : x * factor < 2 ^ w := by
    rw [hfactor]
    rw [pack_mul_map, List.map_map]
    have hbound : ∀ a ∈ positions.map (fun p => x * 2 ^ (offset - p)), a < 2 ^ width := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact scatter_product_bound width offset x hfit hx p
    have hl := pack_bound width _ hbound
    simp only [List.length_map] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) hword)
  have ho : offset < 2 ^ w := (hoffset.le.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hshift : (W x * W factor) >>> (W offset).toNat = W ((x * factor) >>> offset) := by
    apply BitVec.eq_of_toNat_eq
    have ht : (x * factor) >>> offset < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hprod
    simp only [W, BitVec.ofNat_mul_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ht]
  have hres : W ((x * factor) >>> offset) &&& W (ones width positions.length) =
      W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_and]
    exact congrArg (BitVec.ofNat w) (scatterBits_correct width offset x positions hoffset hfit hx hpositions)
  rw [hshift, hres]

set_option maxHeartbeats 500000 in
theorem scatterPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width offset x : ℕ) (positions : List ℕ)
    (hoffset : offset < width) (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let W := BitVec.ofNat w
    let start := (((m.setReg 0 (.word (W x))).setReg 1 (.word
      (W (pack width (positions.map fun p => 2 ^ (offset - p)))))).setReg 2 (.word (W offset))).setReg 3
      (.word (W (ones width positions.length)))
    let f := run junk scatterPackedBits ω ⟨0, start, .running⟩ 4
    f.status = .halted ∧ f.mem.regs 0 = .word (W (pack width (positions.map fun p =>
      if x.testBit p then 1 else 0))) ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧
      f.mem.coin = m.coin := by
  intro W start f
  have hconv := scatterPackedBits_eval w width offset x positions hoffset hfit hx hwidth hword hpositions
  simp [f, start, W, run, Function.iterate_succ_apply', step, scatterPackedBits, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_mul_ofNat, hconv]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private theorem and_shifted_mask (x mask lo : ℕ) :
    x &&& (mask <<< lo) = ((x >>> lo) &&& mask) <<< lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : lo ≤ i
  · have he : lo + (i - lo) = i := Nat.add_sub_of_le hi
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi, he]
  · simp [Nat.testBit_and, Nat.testBit_shiftLeft, hi]

theorem pack_band (r : ℕ) (a mid b : List ℕ)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hm : ∀ x ∈ mid, x < 2 ^ r) :
    pack r (a ++ mid ++ b) &&& ((2 ^ (r * mid.length) - 1) <<< (r * a.length)) =
      pack r mid <<< (r * a.length) := by
  rw [and_shifted_mask, List.append_assoc, (pack_split r a (mid ++ b) ha).2,
    (pack_split r mid b hm).1]

private theorem pack_zeroFields (r n : ℕ) : pack r (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, pack, ih, Nat.mul_zero, Nat.zero_add]

private theorem zipXor_zero_right (xs : List ℕ) :
    xs.zipWith (· ^^^ ·) (List.replicate xs.length 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_zero, ih]

private theorem zipXor_zero_left (xs : List ℕ) :
    (List.replicate xs.length 0).zipWith (· ^^^ ·) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.zero_xor, ih]

private theorem zipXor_same (xs : List ℕ) :
    xs.zipWith (· ^^^ ·) xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, Nat.xor_self, ih]

theorem pack_xor_band (r : ℕ) (a mid b band : List ℕ) (hr : 0 < r)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hm : ∀ x ∈ mid, x < 2 ^ r) (hb : ∀ x ∈ b, x < 2 ^ r)
    (hlen : mid.length = band.length) (hband : ∀ x ∈ band, x < 2 ^ r) :
    pack r (a ++ mid ++ b) ^^^ (pack r band <<< (r * a.length)) =
      pack r (a ++ (mid.zipWith (· ^^^ ·) band) ++ b) := by
  let pad := List.replicate a.length 0 ++ band ++ List.replicate b.length 0
  have hpack : pack r pad = pack r band <<< (r * a.length) := by
    rw [show pad = List.replicate a.length 0 ++ (band ++ List.replicate b.length 0) by
      simp [pad, List.append_assoc], pack_append, pack_append, List.length_replicate,
      pack_zeroFields, pack_zeroFields, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
      Nat.shiftLeft_eq, Nat.mul_comm]
  have hfit : ∀ x ∈ a ++ mid ++ b, x < 2 ^ r := by
    intro x hx
    simp only [List.mem_append] at hx
    exact hx.elim (fun h => h.elim (ha x) (hm x)) (hb x)
  have hpad : ∀ x ∈ pad, x < 2 ^ r := by
    intro x hx
    simp only [pad, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [(List.mem_replicate.mp hx).2]
      exact Nat.two_pow_pos _
    · exact hband x hx
    · rw [(List.mem_replicate.mp hx).2]
      exact Nat.two_pow_pos _
  rw [← hpack, pack_xor _ hr _ _ (by simp [pad, hlen]) hfit hpad]
  apply congrArg (pack r)
  change (a ++ mid ++ b).zipWith (· ^^^ ·)
    (List.replicate a.length 0 ++ band ++ List.replicate b.length 0) =
      a ++ (mid.zipWith (· ^^^ ·) band) ++ b
  rw [List.zipWith_append (by simp [hlen]), List.zipWith_append (by simp),
    zipXor_zero_right, zipXor_zero_right]

theorem pack_replace_band (r : ℕ) (a mid b replacement : List ℕ) (hr : 0 < r)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hm : ∀ x ∈ mid, x < 2 ^ r) (hb : ∀ x ∈ b, x < 2 ^ r)
    (hlen : mid.length = replacement.length) (hnew : ∀ x ∈ replacement, x < 2 ^ r) :
    pack r (a ++ mid ++ b) ^^^ (pack r mid <<< (r * a.length)) ^^^
      (pack r replacement <<< (r * a.length)) = pack r (a ++ replacement ++ b) := by
  rw [pack_xor_band r a mid b mid hr ha hm hb rfl hm, zipXor_same]
  have hz : ∀ x ∈ List.replicate mid.length 0, x < 2 ^ r := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact Nat.two_pow_pos _
  rw [pack_xor_band r a _ b replacement hr ha hz hb (by simp [hlen]) hnew, hlen, zipXor_zero_left]

theorem pack_band_shl (r d lo : ℕ) (xs : List ℕ) :
    (pack r xs <<< lo) <<< d = pack r (xs.map (· <<< d)) <<< lo := by
  simp only [Nat.shiftLeft_eq]
  rw [show xs.map (· * 2 ^ d) = xs.map (2 ^ d * ·) by
    apply List.map_congr_left; intro x _; exact Nat.mul_comm _ _,
    ← pack_mul_map]
  ring

theorem pack_band_shr (r d lo : ℕ) (xs : List ℕ) (hex : ∀ x ∈ xs, 2 ^ d ∣ x) :
    (pack r xs <<< lo) >>> d = pack r (xs.map (· >>> d)) <<< lo := by
  let ys := xs.map (· >>> d)
  have he : ys.map (2 ^ d * ·) = xs := by
    dsimp only [ys]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_def, id_eq, Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel' (hex x hx)
  have hp : pack r xs = 2 ^ d * pack r ys := by
    rw [pack_mul_map, he]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hp, Nat.mul_assoc,
    Nat.mul_comm (2 ^ d), Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

@[simp] theorem Mem.putWords_heap {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).heap = m.heap := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_next {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).next = m.next := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_coin {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).coin = m.coin := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.setReg_self_value {w : ℕ} (m : Mem w) (r : ℕ) :
    m.setReg r (m.regs r) = m := by
  cases m
  simp [Mem.setReg, Function.update_eq_self]

theorem Mem.putWords_existing {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ)
    (h : ∀ i (hi : i < xs.length), m.regs (start + i) = .word (BitVec.ofNat w xs[i])) :
    m.putWords start xs = m := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have hx := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hx
    have hstart : m.setReg start (.word (BitVec.ofNat w x)) = m := by
      rw [← hx, Mem.setReg_self_value]
    rw [Mem.putWords, hstart]
    apply ih
    intro i hi
    rw [show start + 1 + i = start + (i + 1) by omega]
    exact h (i + 1) (by simpa using hi)

end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

def shiftBandDigit (right : Bool) (d x : ℕ) : ℕ :=
  if right then x >>> d else x <<< d

/-- Isolate the selected interval, clear it in the original word, and
put the shifted interval back. Registers zero through three contain
the packed word, start bit, interval width in bits and shift amount. -/
def shiftPackedBand (right : Bool) : Program :=
  [.const 4 1, .bin .shl 5 4 2, .bin .sub 5 5 4, .bin .shl 5 5 1,
    .bin .and 6 0 5, .bin .xor 0 0 6, .bin (if right then .shr else .shl) 6 6 3,
    .bin .xor 0 0 6, .halt]

set_option maxHeartbeats 1200000 in
theorem shiftPackedBand_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r d : ℕ) (right : Bool) (a mid b : List ℕ) (hr : 0 < r) (hw : 0 < w) (hd : d < 2 ^ w)
    (hwidth : r * (a ++ mid ++ b).length ≤ w)
    (ha : ∀ x ∈ a, x < 2 ^ r) (hmid : ∀ x ∈ mid, x < 2 ^ r) (hb : ∀ x ∈ b, x < 2 ^ r)
    (hnew : ∀ x ∈ mid, shiftBandDigit right d x < 2 ^ r)
    (hdiv : right = true → ∀ x ∈ mid, 2 ^ d ∣ x) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [pack r (a ++ mid ++ b), r * a.length, r * mid.length, d]
    let out := run junk (shiftPackedBand right) ω ⟨0, start, .running⟩ 9
    out.status = .halted ∧ out.mem.regs 0 = .word (W (pack r (a ++ mid.map (shiftBandDigit right d) ++ b))) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W start out
  let lo := r * a.length
  let span := r * mid.length
  let input := pack r (a ++ mid ++ b)
  let mask := (2 ^ span - 1) <<< lo
  let active := pack r mid <<< lo
  let updated := mid.map (shiftBandDigit right d)
  let fresh := pack r updated <<< lo
  have hlen : (a ++ mid ++ b).length = a.length + mid.length + b.length := by simp [Nat.add_assoc]
  have hwlo : lo < 2 ^ w := by
    have h := Nat.mul_le_mul_left r (show a.length ≤ (a ++ mid ++ b).length by rw [hlen]; omega)
    exact (h.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hwspan : span < 2 ^ w := by
    have h := Nat.mul_le_mul_left r (show mid.length ≤ (a ++ mid ++ b).length by rw [hlen]; omega)
    exact (h.trans hwidth).trans_lt Nat.lt_two_pow_self
  have hvalues : ∀ x ∈ a ++ mid ++ b, x < 2 ^ r := by
    intro x hx
    simp only [List.mem_append] at hx
    exact hx.elim (fun h => h.elim (ha x) (hmid x)) (hb x)
  have hin : input < 2 ^ w :=
    (pack_bound r _ hvalues).trans_le (Nat.pow_le_pow_right (by decide) hwidth)
  have hand : input &&& mask = active := pack_band r a mid b ha hmid
  have hac : active < 2 ^ w := by rw [← hand, Nat.and_comm]; exact Nat.and_lt_two_pow _ hin
  have hvalues' : ∀ x ∈ updated, x < 2 ^ r := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hnew v hv
  have hrel : input ^^^ active ^^^ fresh = pack r (a ++ updated ++ b) :=
    pack_replace_band r a mid b updated hr ha hmid hb (by simp [updated]) hvalues'
  have hcm : (1#w <<< (W span).toNat) - 1#w = W (2 ^ span - 1) := word_mask w span hw hwspan
  have hmask : W (2 ^ span - 1) <<< (W lo).toNat = W mask := word_shl w _ _ hwlo
  have hactive : W input &&& W mask = W active := by
    rw [show W input &&& W mask = W (input &&& mask) from BitVec.ofNat_and.symm, hand]
  have hfinal : W input ^^^ W active ^^^ W fresh = W (pack r (a ++ updated ++ b)) := by
    rw [show W input ^^^ W active = W (input ^^^ active) from BitVec.ofNat_xor.symm,
      show W (input ^^^ active) ^^^ W fresh = W (input ^^^ active ^^^ fresh) from BitVec.ofNat_xor.symm, hrel]
  have hop : (if right then BinOp.shr else BinOp.shl).eval (W active) (W d) = W fresh := by
    cases right
    · change W active <<< (W d).toNat = _
      rw [word_shl w _ _ hd]
      exact congrArg W (pack_band_shl r d lo mid)
    · change W active >>> (W d).toNat = _
      rw [word_shr w _ _ hac hd]
      exact congrArg W (pack_band_shr r d lo mid (hdiv rfl))
  have hstate : start = m.putWords 0 [input, lo, span, d] := rfl
  dsimp only [W] at hcm hmask hactive hop hfinal
  dsimp only [out]
  rw [hstate]
  cases right <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BinOp.eval] at hop <;>
    simp [shiftPackedBand, run, Function.iterate_succ_apply', step, Mem.putWords, Mem.setReg,
      Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, -BitVec.ofNat_xor,
      hcm, hmask, hactive, hop, hfinal, W, List.append_assoc] <;> rfl

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

def keepBelow (i x : ℕ) : ℕ := x &&& (2 ^ i - 1)

def keepAtOrAbove (i x : ℕ) : ℕ := x ^^^ keepBelow i x

def insertZeroBit (i x : ℕ) : ℕ := keepBelow i x ^^^ (keepAtOrAbove i x <<< 1)

private theorem pack_repeated (r n v : ℕ) :
    v * ones r n = pack r (List.replicate n v) := by
  unfold ones
  rw [pack_mul_map]
  simp

private theorem zipWith_repeated_and (mask : ℕ) (xs : List ℕ) :
    xs.zipWith (· &&& ·) (List.replicate xs.length mask) = xs.map (· &&& mask) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons, ih]

private theorem zipWith_two_maps (g : ℕ → ℕ → ℕ) (a b : ℕ → ℕ) (xs : List ℕ) :
    (xs.map a).zipWith g (xs.map b) = xs.map (fun x => g (a x) (b x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- Open a zero column in every row with one mask and a single shift.
Each old row has at least one available high bit. -/
theorem pack_insertZeroBit (r i : ℕ) (xs : List ℕ) (hr : 0 < r) (hi : i < r)
    (hxs : ∀ x ∈ xs, x < 2 ^ (r - 1)) :
    let t := pack r xs
    let low := t &&& ((2 ^ i - 1) * ones r xs.length)
    low ^^^ ((t ^^^ low) <<< 1) = pack r (xs.map (insertZeroBit i)) := by
  intro t low
  let lowRows := xs.map (keepBelow i)
  let highRows := xs.map (keepAtOrAbove i)
  have hpow : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hmask : 2 ^ i - 1 < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans (Nat.pow_lt_pow_right (by decide) hi)
  have hlow : low = pack r lowRows := by
    change pack r xs &&& ((2 ^ i - 1) * ones r xs.length) = _
    rw [pack_repeated, pack_and r hr _ _ (by simp) (fun x hx => (hxs x hx).trans_le hpow)]
    · rw [zipWith_repeated_and]
      rfl
    · intro x hx
      rw [(List.mem_replicate.mp hx).2]
      exact hmask
  have low_fit (x : ℕ) (hx : x ∈ xs) : keepBelow i x < 2 ^ (r - 1) := by
    unfold keepBelow
    rw [Nat.and_comm]
    exact Nat.and_lt_two_pow _ (hxs x hx)
  have high_fit (x : ℕ) (hx : x ∈ xs) : keepAtOrAbove i x < 2 ^ (r - 1) :=
    Nat.xor_lt_two_pow (hxs x hx) (low_fit x hx)
  have fit0 : ∀ x ∈ lowRows, x < 2 ^ r := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (low_fit y hy).trans_le hpow
  have hhi : t ^^^ low = pack r highRows := by
    rw [hlow]
    change pack r xs ^^^ pack r lowRows = _
    have hl : xs.length = lowRows.length := by simp [lowRows]
    rw [pack_xor r hr xs lowRows hl (fun x hx => (hxs x hx).trans_le hpow) fit0]
    have he := zipWith_two_maps (· ^^^ ·) id (keepBelow i) xs
    rw [List.map_id] at he
    exact congrArg (pack r) he
  have hshift : (pack r highRows) <<< 1 = pack r (highRows.map (· <<< 1)) := by
    simpa only [Nat.shiftLeft_zero] using pack_band_shl r 1 0 highRows
  have fit1 : ∀ x ∈ highRows.map (· <<< 1), x < 2 ^ r := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have h := Nat.mul_lt_mul_of_pos_right (high_fit p hp) (Nat.two_pow_pos 1)
    simpa only [Nat.shiftLeft_eq, ← pow_add, Nat.sub_add_cancel hr] using h
  rw [hhi, hshift, hlow, pack_xor r hr _ _ (by simp [lowRows, highRows]) fit0 fit1, List.map_map]
  exact congrArg (pack r) (zipWith_two_maps _ _ _ _)

def insertPackedZeroColumn : Program :=
  [.const 3 1, .bin .shl 4 3 1, .bin .sub 4 4 3, .bin .mul 4 4 2,
   .bin .and 5 0 4, .bin .xor 0 0 5, .bin .shl 0 0 3, .bin .xor 0 5 0, .halt]

set_option maxHeartbeats 1400000 in
theorem insertPackedZeroColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r i : ℕ) (xs : List ℕ) (hr : 0 < r) (hi : i < r) (hw : r ≤ w)
    (hxs : ∀ x ∈ xs, x < 2 ^ (r - 1)) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [pack r xs, i, ones r xs.length]
    let out := run junk insertPackedZeroColumn ω ⟨0, start, .running⟩ 9
    out.status = .halted ∧ out.mem.regs 0 = .word (W (pack r (xs.map (insertZeroBit i)))) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W start out
  let t := pack r xs
  let mask := (2 ^ i - 1) * ones r xs.length
  let low := t &&& mask
  have hiw : i < 2 ^ w := (hi.trans_le hw).trans Nat.lt_two_pow_self
  have hwpos : 0 < w := hr.trans_le hw
  have hmask : (1#w <<< (W i).toNat) - 1#w = W (2 ^ i - 1) := word_mask w i hwpos hiw
  have hrepeat : W (2 ^ i - 1) * W (ones r xs.length) = W mask := BitVec.ofNat_mul_ofNat _ _
  have hand : W t &&& W mask = W low := BitVec.ofNat_and.symm
  have hhigh : W t ^^^ W low = W (t ^^^ low) := BitVec.ofNat_xor.symm
  have hshift : W (t ^^^ low) <<< (1 : ℕ) = W ((t ^^^ low) <<< 1) := by
    have h : 1 < 2 ^ w := Nat.one_lt_two_pow hwpos.ne'
    have he := word_shl w (t ^^^ low) 1 h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] using he
  have hfinal : W low ^^^ W ((t ^^^ low) <<< 1) = W (pack r (xs.map (insertZeroBit i))) := by
    dsimp only [W]
    rw [← BitVec.ofNat_xor]
    exact congrArg (BitVec.ofNat w) (pack_insertZeroBit r i xs hr hi hxs)
  dsimp only [W, t] at hmask hrepeat hand hhigh hshift hfinal
  have h1 : (1#w).toNat = 1 := by
    change (BitVec.ofNat w 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hwpos.ne')]
  simp [out, start, W, run, Function.iterate_succ_apply', step, insertPackedZeroColumn, Mem.putWords,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor,
    -BitVec.ofNat_pow, hmask, hrepeat, hand, hhigh, h1, hshift, hfinal]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement

def offsetConfig {w : ℕ} (base : ℕ) (c : Config w) : Config w :=
  { c with pc := base + c.pc }

private theorem lookup_relocated (pre code post : Program) (pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.relocated pre.length) ++ post)[pre.length + pc]? =
      code[pc]?.map (Instr.relocated pre.length) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hm : pc < (code.map (Instr.relocated pre.length)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hm, List.getElem?_map]

/-- A relocated instruction has exactly the same register and heap
effect with or without surrounding code. -/
theorem step_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (hpc : c.status = .running → c.pc < code.length) :
    step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  rcases c with ⟨pc, mem, status⟩
  by_cases hc : status = .running
  · subst status
    have hp : pc < code.length := hpc rfl
    have hf := lookup_relocated pre code post pc hp
    have lookup : code[pc]? = some code[pc] := List.getElem?_eq_getElem hp
    rw [lookup, Option.map_some] at hf
    simp only [step, offsetConfig, ne_eq, eq_self, not_true_eq_false, ↓reduceIte, hf, lookup]
    cases code[pc] <;> simp only [Instr.relocated, Nat.add_assoc]
    all_goals repeat first | rfl | (split <;> (try simp_all [Nat.add_assoc]))
  · simp [step, hc, offsetConfig]

/-- Run a verified fragment inside a larger program, as long as its
running states remain in the fragment. -/
theorem run_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hpc : ∀ k < n, (run junk code ω c k).status = .running →
      (run junk code ω c k).pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
      (run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω (offsetConfig pre.length c) n) =
      offsetConfig pre.length (step junk code ω (run junk code ω c n))
    rw [ih (fun k hk => hpc k (hk.trans (Nat.lt_succ_self _)))]
    exact step_relocated junk ω pre code post (run junk code ω c n) (hpc n (Nat.lt_succ_self _))


private theorem lookup_linked (pre code post : Program) (r dst pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.linked pre.length r dst) ++ post)[pre.length + pc]? =
      some (Instr.linked pre.length r dst code[pc]) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hmap : pc < (code.map (Instr.linked pre.length r dst)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hmap, List.getElem?_map,
    List.getElem?_eq_getElem hpc]
  rfl

theorem step_linked_before_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hbefore : (step junk code ω c).status ≠ .halted) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  by_cases hr : c.status = .running
  · have old := List.getElem?_eq_getElem hp
    have hnot : code[c.pc] ≠ .halt := by
      intro hh
      exact hbefore (by simp [step, hr, old, hh])
    have hlink : Instr.linked pre.length r dst code[c.pc] = Instr.relocated pre.length code[c.pc] := by
      cases he : code[c.pc] with
      | halt => exact False.elim (hnot he)
      | _ => rfl
    have new := lookup_linked pre code post r dst c.pc hp
    have relocated := lookup_relocated pre code post c.pc hp
    rw [old, Option.map_some] at relocated
    have same : step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) =
        step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
          (offsetConfig pre.length c) := by
      simp only [step, offsetConfig, new, hlink, relocated]
    exact same.trans (step_relocated junk ω pre code post c (fun _ => hp))
  · simp [step, offsetConfig, hr]

theorem step_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hrun : c.status = .running) (hretn : (step junk code ω c).status = .halted)
    (hreg : c.mem.regs r ≠ .word 0) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) = ⟨dst, (step junk code ω c).mem, .running⟩ := by
  have old := List.getElem?_eq_getElem hp
  obtain ⟨ins, hins⟩ : ∃ ins, code[c.pc]? = some ins := ⟨code[c.pc], old⟩
  have hh : ins = .halt := by
    cases ins <;> simp [step, hrun, hins] at hretn ⊢
    all_goals repeat first | (solve | simp_all) | split at hretn
  subst ins
  have hi : code[c.pc] = .halt := Option.some.inj (old.symm.trans hins)
  have new := lookup_linked pre code post r dst c.pc hp
  rw [hi] at new
  simp only [step, offsetConfig, hrun, ne_eq, eq_self, not_true_eq_false, ↓reduceIte,
    hins, new, Instr.linked, if_neg hreg]

/-- Execute an independently verified fragment up to its first halt.
The linked version returns to the caller at that step with the same
memory, register values, and coin position. -/
theorem run_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (n : ℕ)
    (hpc : ∀ k ≤ n, (run junk code ω c k).pc < code.length)
    (hrun : ∀ k ≤ n, (run junk code ω c k).status = .running)
    (hhalt : (run junk code ω c (n + 1)).status = .halted)
    (hreg : (run junk code ω c n).mem.regs r ≠ .word 0) :
    run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) (n + 1) =
      ⟨dst, (run junk code ω c (n + 1)).mem, .running⟩ := by
  have heq (k : ℕ) (hk : k ≤ n) :
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) k =
        offsetConfig pre.length (run junk code ω c k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
            (offsetConfig pre.length c) k) =
          offsetConfig pre.length (step junk code ω (run junk code ω c k))
      rw [ih (Nat.le_of_succ_le hk)]
      exact step_linked_before_return junk ω pre code post r dst _ (hpc k (Nat.le_of_succ_le hk))
        (by
          have hh := hrun (k + 1) hk
          simp only [run, Function.iterate_succ_apply'] at hh
          rw [show (step junk code ω (run junk code ω c k)).status = .running from hh]
          decide)
  simp only [run, Function.iterate_succ_apply']
  change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
    (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
      (offsetConfig pre.length c) n) =
      ⟨dst, (step junk code ω (run junk code ω c n)).mem, .running⟩
  rw [heq n le_rfl]
  refine step_linked_return junk ω pre code post r dst _ (hpc n le_rfl) (hrun n le_rfl) ?_ hreg
  simpa only [run, Function.iterate_succ_apply'] using hhalt

/-- The ordinary fall-through and every branch destination stay inside
the fragment until it executes an explicit halt. -/
def Instr.inside (len pc : ℕ) : Instr → Prop
  | .halt => True
  | .bnz _ dst => pc + 1 < len ∧ dst < len
  | _ => pc + 1 < len

def ClosedFragment (code : Program) : Prop :=
  ∀ (pc : ℕ) (h : pc < code.length), code[pc].inside code.length pc

/-- Registers changed by an instruction. Heap writes do not change any
register except the destination of allocation. -/
def Instr.destination : Instr → Option ℕ
  | .const d _ | .mov d _ | .bin _ d _ _ | .msb d _ | .eq d _ _ | .load d _ _ |
    .alloc d _ | .unif d _ => some d
  | _ => none

def PrivateRegister (code : Program) (r : ℕ) : Prop :=
  ∀ ins ∈ code, ins.destination ≠ some r

private theorem step_inside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} (hsafe : ClosedFragment code) (c : Config w) (h : c.pc < code.length) :
    (step junk code ω c).pc < code.length := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    change pc < code.length at h
    obtain ⟨ins, old⟩ : ∃ ins, code[pc]? = some ins := ⟨code[pc], List.getElem?_eq_getElem h⟩
    have hi : code[pc] = ins := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans old)
    have hc := hsafe pc h
    rw [hi] at hc
    cases ins <;> simp [step, old, Instr.inside] at hc ⊢
    all_goals repeat first | exact h | exact hc | exact hc.1 | exact hc.2 | split
  · simpa [step, hr] using h

theorem run_closed_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (n : ℕ)
    (hsafe : ClosedFragment code) (hc : c.pc < code.length) :
    run junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) n =
      offsetConfig pre.length (run junk code ω c n) := by
  apply run_relocated
  have hpos (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  exact fun k _ _ => hpos k

private theorem step_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) :
    (step junk code ω c).mem.regs r = c.mem.regs r := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    cases h : code[pc]? with
    | none => simp [step, h]
    | some ins =>
      have hd := hreg ins (List.mem_of_getElem? h)
      cases ins <;> simp [step, h, Instr.destination] at hd ⊢
      all_goals repeat first | rfl | (solve | simp [Mem.setReg, Ne.symm hd, Function.update]) | split
  · simp [step, hr]

theorem run_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) (k : ℕ) :
    (run junk code ω c k).mem.regs r = c.mem.regs r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, Function.iterate_succ_apply']
    exact (step_private_register junk ω hreg _).trans ih

private theorem run_stops_permanently {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (code : Program) (c : Config w) (hc : c.status ≠ .running) (n : ℕ) :
    run junk code ω c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk code ω (run junk code ω c n) = c
    rw [ih]
    simp [step, hc]

/-- A closed fragment that halts can be linked from its proven standalone
contract. No instruction in the fragment may write the reserved register. -/
theorem link_halting_fragment {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst T : ℕ) (c : Config w)
    (hpc : c.pc < code.length) (hc : c.status = .running)
    (hsafe : ClosedFragment code) (hpriv : PrivateRegister code r)
    (hnonzero : c.mem.regs r ≠ .word 0) (hhalt : (run junk code ω c T).status = .halted) :
    ∃ t ≤ T,
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) t =
        ⟨dst, (run junk code ω c T).mem, .running⟩ := by
  let H : Halts junk code ω c := ⟨T, hhalt⟩
  let t := Nat.find H
  have htime : t ≤ T := Nat.find_min' H hhalt
  have hfix : (run junk code ω c t).status = .halted := Nat.find_spec H
  have hrun (k : ℕ) (hk : k < t) : (run junk code ω c k).status = .running := by
    let ck := run junk code ω c k
    by_contra hn
    have hsplit : run junk code ω c t = run junk code ω ck (t - k) := by
      have hsum : k + (t - k) = t := by omega
      conv_lhs => rw [← hsum]
      simp only [ck, run, Function.iterate_add_apply, Nat.add_comm k (t - k)]
    rw [hsplit, run_stops_permanently junk ω code ck hn] at hfix
    exact Nat.not_le_of_lt hk (Nat.find_min' H hfix)
  have hpc' (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hpc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  have hfinal : (run junk code ω c t).mem = (run junk code ω c T).mem := by
    have hsum : t + (T - t) = T := by omega
    conv_rhs => rw [← hsum]
    have hstep : run junk code ω c (t + (T - t)) =
        run junk code ω (run junk code ω c t) (T - t) := by
      simp only [run, Function.iterate_add_apply, Nat.add_comm t (T - t)]
    have hstop : (run junk code ω c t).status ≠ .running := by rw [hfix]; decide
    rw [hstep, run_stops_permanently junk ω code (run junk code ω c t) hstop]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 from by
    intro hzero
    rw [hzero] at hfix
    have hzero' : c.status = .halted := hfix
    rw [hc] at hzero'
    contradiction)
  refine ⟨t, htime, ?_⟩
  rw [← hfinal]
  have hh : (run junk code ω c (k + 1)).status = .halted := by simpa only [hk] using hfix
  simpa only [hk, Nat.succ_eq_add_one] using run_linked_return junk ω pre code post r dst c k
    (fun j _ => hpc' j) (fun j hj => hrun j (by omega)) hh
    (fun Hzero => hnonzero ((run_private_register junk ω hpriv c k).symm.trans Hzero))

end DynStrings.Supplement


namespace DynStrings.Supplement

private instance (len pc : ℕ) (ins : Instr) : Decidable (ins.inside len pc) := by
  cases ins <;> unfold Instr.inside <;> infer_instance

/-- Finite check of branch destinations and the reserved return register. -/
def checkLinkedFragment (code : Program) (ret : ℕ) : Bool :=
  ((List.range code.length).all fun pc =>
    match code[pc]? with
    | some ins => decide (ins.inside code.length pc)
    | none => false) &&
  (code.all fun ins => decide (ins.destination ≠ some ret))

theorem checkLinkedFragment_sound {code : Program} {ret : ℕ}
    (h : checkLinkedFragment code ret = true) : ClosedFragment code ∧ PrivateRegister code ret := by
  unfold checkLinkedFragment at h
  obtain ⟨hpc, hreg⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro pc hk
    have he := List.all_eq_true.mp hpc pc (List.mem_range.mpr hk)
    rw [List.getElem?_eq_getElem hk] at he
    exact of_decide_eq_true he
  · intro ins hi
    exact of_decide_eq_true (List.all_eq_true.mp hreg ins hi)

/-- The compositional time and state certificate of a linked sequence.
Every individual run is the corresponding verified standalone fragment. -/
inductive FragmentSequenceTrace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ) :
    List Program → ℕ → Mem w → Mem w → Prop where
  | nil (m : Mem w) : FragmentSequenceTrace junk ω ret [] 0 m m
  | cons {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
      (hpc : 0 < code.length) (closed : ClosedFragment code)
      (priv : PrivateRegister code ret) (hreg : m.regs ret ≠ .word 0)
      (halting : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
      (tail : FragmentSequenceTrace junk ω ret rest T
        (run junk code ω ⟨0, m, .running⟩ t).mem out) :
      FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out

theorem FragmentSequenceTrace.consChecked {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret : ℕ} {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragment code ret = true) (hne : 0 < code.length)
    (hret : m.regs ret ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω ret rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out := by
  obtain ⟨hpc, hreg⟩ := checkLinkedFragment_sound h
  exact .cons hne hpc hreg hret hs tail

theorem run_add_steps {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem FragmentSequenceTrace.link {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out)
    (pre post : Program) :
    let fragment := linkSequence ret pre.length codes
    ∃ s ≤ T, run junk (pre ++ fragment ++ post) ω ⟨pre.length, m, .running⟩ s =
      ⟨pre.length + fragment.length, out, .running⟩ := by
  induction trace generalizing pre with
  | nil m =>
    exact ⟨0, Nat.zero_le _, rfl⟩
  | @cons code rest m out t T hp hs hr hreg hhalt tail ih =>
    let head := code.map (Instr.linked pre.length ret (pre.length + code.length))
    let pr := pre ++ head
    let suffix := linkSequence ret pr.length rest
    have hprefix : pr.length = pre.length + code.length := by simp [pr, head]
    obtain ⟨a, ha, hrun⟩ := link_halting_fragment junk ω pre code (suffix ++ post)
      ret (pre.length + code.length) t ⟨0, m, .running⟩ hp rfl hs hr hreg hhalt
    have hrun' : run junk ((pr ++ suffix) ++ post) ω ⟨pre.length, m, .running⟩ a =
        ⟨pr.length, (run junk code ω ⟨0, m, .running⟩ t).mem, .running⟩ := by
      simpa only [List.append_assoc, offsetConfig, Nat.add_zero, pr, head, hprefix] using hrun
    obtain ⟨b, hb, htail⟩ := ih pr
    have hbody : linkSequence ret pre.length (code :: rest) = head ++ suffix := by
      dsimp only [linkSequence, suffix]
      rw [hprefix]
    have hfinal : pr.length + suffix.length =
        pre.length + (linkSequence ret pre.length (code :: rest)).length := by
      rw [hbody]
      simp only [pr, List.length_append, Nat.add_assoc]
    refine ⟨a + b, Nat.add_le_add ha hb, ?_⟩
    have hjoin : pre ++ linkSequence ret pre.length (code :: rest) ++ post =
        pr ++ suffix ++ post := by
      rw [hbody]
      simp only [pr, List.append_assoc]
    rw [hjoin, run_add_steps, hrun', ← hfinal]
    exact htail

/-- Check that every register written by a fragment is below the boundary. -/
def writesBelow (code : Program) (bound : ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun i => decide (i < bound))).getD true

theorem writesBelow_private {code : Program} {bound r : ℕ}
    (h : writesBelow code bound = true) (hr : bound ≤ r) :
    PrivateRegister code r := by
  intro ins hi he
  have ht := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at ht
  exact Nat.not_lt_of_ge hr ht

theorem run_preserves_high {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {bound : ℕ} (h : writesBelow code bound = true)
    (c : Config w) (t : ℕ) (r : ℕ) (hr : bound ≤ r) :
    (run junk code ω c t).mem.regs r = c.mem.regs r :=
  run_private_register junk ω (writesBelow_private h hr) c t

theorem run_stable {w : ℕ} (junk : ℕ → ℕ → BitVec w) (code : Program) (ω : Coins)
    (c : Config w) (h : c.status ≠ .running) (t : ℕ) :
    run junk code ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add_steps, ih]
    simpa only [run, Function.iterate_one] using (show step junk code ω c = c by simp [step, h])


theorem FragmentSequenceTrace.append {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins} {ret : ℕ}
    {codes next : List Program} {T U : ℕ} {m mid out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m mid)
    (tail : FragmentSequenceTrace junk ω ret next U mid out) :
    FragmentSequenceTrace junk ω ret (codes ++ next) (T + U) m out := by
  induction tr with
  | nil m => simpa using tail
  | cons hp hs hpriv hreg hhalt tail₁ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons hp hs hpriv hreg hhalt (ih tail)

/-- Add a final halt and pad the time bound of an independently
verified sequence at any program address. -/
theorem FragmentSequenceTrace.haltAt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) (pre : Program) :
    let body := linkSequence ret pre.length codes
    run junk (pre ++ body ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
      ⟨pre.length + body.length, out, .halted⟩ := by
  intro body
  let code := pre ++ body
  obtain ⟨s, hs, he⟩ := trace.link junk ω ret pre [.halt]
  have hstep : step junk (code ++ [.halt]) ω ⟨code.length, out, .running⟩ =
      ⟨code.length, out, .halted⟩ := by
    have hi : (code ++ [.halt])[code.length]? = some .halt := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    simp [step, hi]
  have he' : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ s =
      ⟨code.length, out, .running⟩ := by
    simpa only [code, List.length_append, body] using he
  have hrun : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (s + 1) =
      ⟨code.length, out, .halted⟩ := by
    rw [run_add_steps, he']
    exact hstep
  change run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
    ⟨pre.length + body.length, out, .halted⟩
  rw [show T + 1 = (s + 1) + ((T + 1) - (s + 1)) by omega, run_add_steps, hrun,
    run_stable _ _ _ _ (by change Status.halted ≠ Status.running; decide)]
  simp only [code, List.length_append]

theorem FragmentSequenceTrace.halt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) :
    let code := linkSequence ret 0 codes
    run junk (code ++ [.halt]) ω ⟨0, m, .running⟩ (T + 1) =
      ⟨code.length, out, .halted⟩ := by
  simpa only [List.nil_append, List.length_nil, Nat.zero_add] using trace.haltAt junk ω ret []

end DynStrings.Supplement


namespace DynStrings.Supplement.FusionFields

theorem KeyBlock.copy {w : ℕ} {a b : Mem w} {addr : ℕ} {keys : List ℕ}
    (h : KeyBlock a addr keys) (he : b.heap = a.heap) : KeyBlock b addr keys := by
  constructor
  · rw [he]
    exact h.contents
  · exact h.word_fit

set_option maxHeartbeats 600000 in
theorem confirmRow_missing {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (hzero : m.regs 0 = .word 0) :
    let f := run junk confirmRow ω ⟨0, m, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 0 = .word 0 ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  simp [run, Function.iterate_succ_apply', confirmRow, step, hzero, Mem.setReg,
    Function.update, BinOp.eval]

set_option maxHeartbeats 850000 in
theorem confirmRow_from_match {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (keys : List ℕ) (x i : ℕ) (hi : i < keys.length) (hw : keys.length ≤ w)
    (hx : x < 2 ^ w)
    (hmatch : FusionTrie.Matches keys.toFinset x keys[i])
    (hkeys : KeyBlock m addr keys) (hptr : m.regs 29 = .ptr addr)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x))
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1))) :
    let f := run junk confirmRow ω ⟨0, m, .running⟩ 9
    f.status = .halted ∧ LookupAnswer keys x (f.mem.regs 0) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  let W := BitVec.ofNat w
  obtain ⟨block, hheap, hsize, hdata⟩ := hkeys.contents
  have hload : i < block.size := hi.trans_le hsize
  have hdata' := hdata i hi
  have hiw : i + 1 < 2 ^ w := (Nat.succ_le_of_lt (hi.trans_le hw)).trans_lt Nat.lt_two_pow_self
  have hip : i < 2 ^ w := (Nat.lt_succ_self i).trans hiw
  have hpos : 0 < w := (Nat.zero_le i).trans_lt (hi.trans_le hw)
  have hone : 1 < 2 ^ w := Nat.one_lt_two_pow hpos.ne'
  have hword : W (i + 1) ≠ 0 := by
    intro he
    have h := congrArg BitVec.toNat he
    change (BitVec.ofNat w (i + 1)).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiw] at h
    exact Nat.succ_ne_zero _ h
  have hsub : W (i + 1) - (1#w) = W i := by
    change BitVec.ofNat w (i + 1) - BitVec.ofNat w 1 = BitVec.ofNat w i
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ hone (Nat.succ_pos _), Nat.succ_sub_one]
  have hidx : (W i).toNat = i := by simp [W, Nat.mod_eq_of_lt hip]
  have hkey : keys[i] < 2 ^ w := hkeys.word_fit _ (List.getElem_mem hi)
  have heq : W keys[i] = W x ↔ keys[i] = x := by
    constructor
    · intro he
      have he' := congrArg BitVec.toNat he
      simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkey, Nat.mod_eq_of_lt hx] using he'
    · exact congrArg W
  have hrowNonzero : m.regs 0 ≠ .word 0 := by
    rw [hrow]
    exact fun he => hword (Val.word.inj he)
  have hstart : run junk confirmRow ω ⟨0, m, .running⟩ 1 = ⟨3, m, .running⟩ := by
    simp [run, step, confirmRow]
    exact hrowNonzero
  let read := ((m.setReg 1 (.word 1)).setReg 2 (.word (W i))).setReg 3 (.word (W keys[i]))
  let packed := read.setReg 4 (.word (if keys[i] = x then 1 else 0))
  have hread : run junk confirmRow ω ⟨3, m, .running⟩ 4 = ⟨7, packed, .running⟩ := by
    dsimp only [W] at hsub hidx heq
    simp [run, Function.iterate_succ_apply', confirmRow, step, hrow, hsub, hidx, hptr, hquery,
      hheap, hload, hdata', heq, packed, read, W, Mem.setReg, Function.update, BinOp.eval,
      -BitVec.toNat_ofNat, -BitVec.toNat_sub]
  have hrun : f = run junk confirmRow ω ⟨7, packed, .running⟩ 4 := by
    change run junk confirmRow ω ⟨0, m, .running⟩ 9 = _
    rw [show 9 = 1 + (4 + 4) by decide, run_add_steps, hstart, run_add_steps, hread]
  have hone' : (1 : BitVec w) ≠ 0 := by
    intro he
    have h := congrArg BitVec.toNat he
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hone] at h
    exact Nat.one_ne_zero h
  rw [hrun]
  by_cases he : keys[i] = x
  · have hs : run junk confirmRow ω ⟨7, packed, .running⟩ 4 = ⟨10, packed, .halted⟩ := by
      simp [run, Function.iterate_succ_apply', confirmRow, step, packed, he,
        hpos.ne', Mem.setReg, Function.update]
    rw [hs]
    exact ⟨rfl, Or.inr ⟨i, hi, he, by simp [packed, read, Mem.setReg, Function.update, W, hrow]⟩,
      rfl, rfl, rfl⟩
  · have hm : x ∉ keys := by
      intro hm
      have hself : FusionTrie.Matches keys.toFinset x x := ⟨List.mem_toFinset.mpr hm, by simp⟩
      exact he (FusionTrie.matches_unique hmatch hself)
    have hs : run junk confirmRow ω ⟨7, packed, .running⟩ 4 =
        ⟨9, packed.setReg 0 (.word 0), .halted⟩ := by
      simp [run, Function.iterate_succ_apply', confirmRow, step, packed, he, Mem.setReg, Function.update]
    rw [hs]
    exact ⟨rfl, Or.inl ⟨hm, by simp [Mem.setReg, Function.update]⟩, rfl, rfl, rfl⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- A don't-care position needs no copy of the raw key's bit.
The mutable row can always store zero in such a position. -/
theorem masked_row_match {keys : Finset ℕ} {x key : ℕ} {cols : List ℕ}
    (hc : Covers keys cols) (hkey : key ∈ keys) :
    rowMatches (project cols x.testBit) (project cols (rowBranch keys key))
      (project cols (rowCare keys key)) ↔ Matches keys x key := by
  classical
  have h := projected_key_match (query := x) hc hkey
  change rowMatches (project cols x.testBit) (project cols key.testBit)
    (project cols (rowCare keys key)) ↔ Matches keys x key at h
  rw [← h, rowMatches_iff, rowMatches_iff]
  have he (j : ℕ) (hj : (project cols (rowCare keys key)).testBit j = true) :
      (project cols (rowBranch keys key)).testBit j = (project cols key.testBit).testBit j := by
    simp only [project_bit] at hj ⊢
    cases r : cols[j]? with
    | none => simp [r] at hj
    | some i =>
      have ht : rowCare keys key i = true := by simpa [r] using hj
      simp [r, rowBranch, ht]
  constructor
  · intro h j hj
    exact (h j hj).trans (he j hj)
  · intro h j hj
    exact (h j hj).trans (he j hj).symm

open Classical in
theorem insert_old_row_bits {keys : Finset ℕ} {query first key i : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    let p := branchBit query first
    let mark := decide (i = p ∧ agreeAbove first key p)
    rowCare (insert query keys) key i = (rowCare keys key i || mark) ∧
      rowBranch (insert query keys) key i = (rowBranch keys key i || (mark && first.testBit p)) := by
  intro p mark
  have hc := cares_insert_existing (bit := i) hfirst hq hk
  have hcare : rowCare (insert query keys) key i = (rowCare keys key i || mark) := by
    apply Bool.eq_iff_iff.mpr
    simpa [mark, rowCare, p] using hc
  refine ⟨hcare, ?_⟩
  by_cases he : i = p ∧ agreeAbove first key p
  · have hpos := he.1
    have hmark : mark = true := decide_eq_true he
    have hnew : rowCare (insert query keys) key i = true := by rw [hcare, hmark, Bool.or_true]
    have hne : query ≠ first := fun eq => hq (eq.symm ▸ hfirst.1)
    have hDirection : first.testBit p = key.testBit p := block_direction hfirst hk hne he.2
    have hOld : rowCare keys key i = false := by
      change decide (Cares keys key i) = false
      apply decide_eq_false
      rw [hpos]
      exact old_block_care_clear hfirst hne he.2 hk
    rw [hpos] at hnew hOld
    simp [rowBranch, hmark, hpos, hnew, hOld, hDirection]
  · have hmark : mark = false := decide_eq_false he
    simp [rowBranch, hcare, hmark]

open Classical in
theorem insert_new_row_bits {keys : Finset ℕ} {query first i : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) :
    let p := branchBit query first
    rowCare (insert query keys) query i =
      (decide (i = p) || (decide (p < i) && rowCare keys first i)) ∧
      rowBranch (insert query keys) query i =
        ((decide (i = p) && query.testBit p) || (decide (p < i) && rowBranch keys first i)) := by
  intro p
  have hc : rowCare (insert query keys) query i =
      (decide (i = p) || (decide (p < i) && rowCare keys first i)) := by
    apply Bool.eq_iff_iff.mpr
    simpa [rowCare, p] using cares_insert_new (bit := i) hfirst hq
  refine ⟨hc, ?_⟩
  by_cases he : i = p
  · rw [he] at hc
    simp [rowBranch, hc, he]
  · by_cases he' : p < i
    · have hdir : query.testBit i = first.testBit i := agree_above_branch _ _ _ he'
      simp [rowBranch, hc, he, he', hdir]
    · simp [rowBranch, hc, he, he']

attribute [local irreducible] run

set_option maxHeartbeats 1600000 in
/-- With spare zero columns, wildcard matching still returns the full
trie's row. A fixed row width can be retained as columns are inserted. -/
theorem fixedWidthMaskedMatch_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys columns : List ℕ) (x r : ℕ) (hne : keys ≠ [])
    (hcols : Covers keys.toFinset columns) (hguard : columns.length < r)
    (hr : r ≤ w) (hfit : r * keys.length ≤ w) :
    let W := BitVec.ofNat w
    let q := project columns x.testBit
    let branches := keys.map (fun y => project columns (rowBranch keys.toFinset y))
    let cares := keys.map (fun y => project columns (rowCare keys.toFinset y))
    let start := m.putWords 0 [q, pack r branches, pack r cares, ones r keys.length,
      guards r keys.length, r]
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ (i : ℕ) (hi : i < keys.length), f.mem.regs 0 = .word (W (i + 1)) ∧
        Matches keys.toFinset x keys[i] := by
  intro W q bs cs start f
  have hbs : bs.length = keys.length := by simp [bs]
  have hcs : cs.length = keys.length := by simp [cs]
  have hpow : 2 ^ columns.length ≤ 2 ^ (r - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hB : ∀ b ∈ bs, b < 2 ^ (r - 1) := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact (project_bound _ _).trans_le hpow
  have hC : ∀ c ∈ cs, c < 2 ^ (r - 1) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    exact (project_bound _ _).trans_le hpow
  have hQ : q < 2 ^ (r - 1) := (project_bound _ _).trans_le hpow
  have hrow (i : ℕ) (hi : i < keys.length) :
      rowMatchesAt q bs cs i ↔ Matches keys.toFinset x keys[i] := by
    have hr := masked_row_match (x := x) hcols (List.mem_toFinset.mpr (List.getElem_mem hi))
    have hb : bs[i]? = some (project columns (rowBranch keys.toFinset keys[i])) := by
      simp only [bs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hc : cs[i]? = some (project columns (rowCare keys.toFinset keys[i])) := by
      simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    rw [rowMatchesAt, hb, hc]
    constructor
    · rintro ⟨b, c, eb, ec, hm⟩
      exact hr.mp ((Option.some.inj eb).symm ▸ (Option.some.inj ec).symm ▸ hm)
    · exact fun hm => ⟨_, _, rfl, rfl, hr.mpr hm⟩
  have hs := matchRows_correct junk ω m r q bs cs ((Nat.zero_le _).trans_lt hguard)
    hr (by simpa only [hbs] using hfit) (hbs.trans hcs.symm) hQ hB hC
  have hspec : f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ keys.length, f.mem.regs 0 = .word (W k) ∧
        (∀ i, rowMatchesAt q bs cs i → i < k) ∧ (0 < k → rowMatchesAt q bs cs (k - 1)) := by
    simpa only [f, start, Mem.putWords, hbs] using hs
  obtain ⟨hf, hh, hn, hc, k, hk, hout, hmax, hselected⟩ := hspec
  have hp : 0 < keys.length := List.length_pos_iff.mpr hne
  obtain ⟨y, hy⟩ := exists_match keys.toFinset
    ⟨keys[0], List.mem_toFinset.mpr (List.getElem_mem hp)⟩ x
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy.1)
  have hmi : Matches keys.toFinset x keys[i] := by simpa only [he] using hy
  have hkp := (Nat.zero_le i).trans_lt (hmax i ((hrow i hi).mpr hmi))
  have hidx : k - 1 < keys.length := (Nat.sub_lt hkp Nat.one_pos).trans_le hk
  have heq : k - 1 + 1 = k := Nat.sub_add_cancel hkp
  exact ⟨hf, hh, hn, hc, k - 1, hidx, hout.trans (congrArg (fun n => Val.word (W n)) heq.symm),
    (hrow _ hidx).mp (hselected hkp)⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

private theorem keepBelow_bit (x col i : ℕ) :
    (keepBelow col x).testBit i = (x.testBit i && decide (i < col)) := by
  simp [keepBelow, Bool.and_comm]

private theorem keepAtOrAbove_bit (x col i : ℕ) :
    (keepAtOrAbove col x).testBit i = (x.testBit i && decide (col ≤ i)) := by
  unfold keepAtOrAbove
  rw [Nat.testBit_xor, keepBelow_bit]
  by_cases he : i < col
  · have hx : ¬ col ≤ i := by omega
    simp [he, hx]
  · have hx : col ≤ i := by omega
    simp [he, hx]

theorem insertZeroBit_testBit (x col i : ℕ) :
    (insertZeroBit col x).testBit i =
      if i < col then x.testBit i else if i = col then false else x.testBit (i - 1) := by
  rw [insertZeroBit, Nat.testBit_xor, keepBelow_bit, Nat.testBit_shiftLeft, keepAtOrAbove_bit]
  by_cases hi : i < col
  · have hn : ¬ col ≤ i - 1 := by omega
    simp [hi, hn]
  · by_cases he : i = col
    · subst i
      by_cases hz : col = 0
      · subst col
        simp
      · have hn : ¬ col ≤ col - 1 := by omega
        simp [hn]
    · have hle : col ≤ i - 1 := by omega
      have hone : 1 ≤ i := by omega
      simp [hi, he, hle, hone]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- Opening a zero column agrees with transporting the old projection
to a list with one new, previously unset coordinate. -/
theorem project_insert_zero (lo hi : List ℕ) (p : ℕ) (bit : ℕ → Bool) (hp : bit p = false) :
    insertZeroBit lo.length (project (lo ++ hi) bit) = project (lo ++ p :: hi) bit := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [insertZeroBit_testBit]
  by_cases hl : i < lo.length
  · simp [hl, project_bit, List.getElem?_append_left hl]
  · have hl' : lo.length ≤ i := Nat.le_of_not_gt hl
    by_cases he : i = lo.length
    · simp [he, project_bit, List.getElem?_append_right hl', hp]
    · have hi' : lo.length ≤ i - 1 := by omega
      have hs : i - lo.length = i - 1 - lo.length + 1 := by omega
      simp [hl, he, project_bit, List.getElem?_append_right hl', List.getElem?_append_right hi',
        hs, List.getElem?_cons_succ]

/-- For a newly added significant position the old rows all had
don't-care at that coordinate. Opening the same column in their
care and branch matrices inserts zeros for both. -/
theorem open_significant_column {keys : Finset ℕ} {key p : ℕ} {lo hi : List ℕ}
    (hc : Covers keys (lo ++ hi)) (hk : key ∈ keys) (hp : p ∉ lo ++ hi) :
    insertZeroBit lo.length (project (lo ++ hi) (rowCare keys key)) =
        project (lo ++ p :: hi) (rowCare keys key) ∧
      insertZeroBit lo.length (project (lo ++ hi) (rowBranch keys key)) =
        project (lo ++ p :: hi) (rowBranch keys key) := by
  classical
  have hzero : rowCare keys key p = false := by
    unfold rowCare
    exact decide_eq_false (fun h => hp (hc key hk p h))
  exact ⟨project_insert_zero lo hi p _ hzero, project_insert_zero lo hi p _ (by simp [rowBranch, hzero])⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem project_xor (columns : List ℕ) (f g : ℕ → Bool) :
    project columns (fun i => f i ^^ g i) =
      project columns f ^^^ project columns g := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, project_bit]
  cases columns[j]? <;> simp

theorem project_mark (cols : List ℕ) (p col : ℕ)
    (hcol : ∀ i, cols[i]? = some p ↔ i = col) (value : Bool) :
    project cols (fun i => decide (i = p) && value) = if value then 2 ^ col else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [project_bit]
  cases value
  · cases cols[i]? <;> simp
  · rcases h : cols[i]? with _ | q
    · have hne : i ≠ col := by intro he; have e := (hcol i).mpr he; rw [h] at e; contradiction
      simp [Ne.symm hne]
    · have he : q = p ↔ i = col := by simpa only [h, Option.some.injEq] using hcol i
      change (decide (q = p) && true) = (2 ^ col).testBit i
      simp [he, Nat.testBit_two_pow, eq_comm (a := col)]

open Classical in
private theorem old_row_bits_xor {keys : Finset ℕ} {query first key q : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (hk : key ∈ keys) :
    let p := branchBit query first
    let mark := decide (q = p ∧ agreeAbove first key p)
    rowCare (insert query keys) key q = (rowCare keys key q ^^ mark) ∧
      rowBranch (insert query keys) key q =
        (rowBranch keys key q ^^ (mark && first.testBit p)) := by
  classical
  intro p mark
  have he := insert_old_row_bits (i := q) ha hx hk
  change rowCare (insert query keys) key q = (rowCare keys key q || mark) ∧
    rowBranch (insert query keys) key q = (rowBranch keys key q || (mark && first.testBit p)) at he
  obtain ⟨hc, hb⟩ := he
  by_cases hq : q = p ∧ agreeAbove first key p
  · have hm : mark = true := decide_eq_true hq
    have hne : query ≠ first := fun h => hx (h.symm ▸ ha.1)
    have old : rowCare keys key q = false := by
      unfold rowCare
      apply decide_eq_false
      rw [hq.1]
      exact old_block_care_clear ha hne hq.2 hk
    rw [hc, hb]
    simp [hm, rowBranch, old]
  · have hm : mark = false := decide_eq_false hq
    simp [hm, hc, hb]

open Classical in
/-- Old rows are patched by one column mask after opening a missing
column. The mask changes only rows sharing the matched prefix. -/
theorem patch_projected_old_row {keys : Finset ℕ} {query first key : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (hk : key ∈ keys)
    (cols : List ℕ) (col : ℕ)
    (hcol : ∀ i, cols[i]? = some (branchBit query first) ↔ i = col) :
    let p := branchBit query first
    let mark := if agreeAbove first key p then 2 ^ col else 0
    project cols (rowCare (insert query keys) key) =
        project cols (rowCare keys key) ^^^ mark ∧
      project cols (rowBranch (insert query keys) key) =
        project cols (rowBranch keys key) ^^^ (if first.testBit p then mark else 0) := by
  intro p mark
  let test := fun q => decide (q = p) && decide (agreeAbove first key p)
  let cmp := fun q => decide (q = p) && (decide (agreeAbove first key p) && first.testBit p)
  have hc (q : ℕ) :
      rowCare (insert query keys) key q = (rowCare keys key q ^^ test q) := by
    have he := (old_row_bits_xor (q := q) ha hx hk).1
    by_cases hq : q = p <;> by_cases hh : agreeAbove first key p <;>
      simpa [test, hq, hh, p] using he
  have hb (q : ℕ) :
      rowBranch (insert query keys) key q = (rowBranch keys key q ^^ cmp q) := by
    have he := (old_row_bits_xor (q := q) ha hx hk).2
    by_cases hq : q = p <;> by_cases hh : agreeAbove first key p <;>
      simpa [cmp, hq, hh, p] using he
  have htest : project cols test = mark := by
    have h := project_mark cols p col hcol (decide (agreeAbove first key p))
    simpa only [mark, test, decide_eq_true_eq] using h
  have hcmp : project cols cmp = if first.testBit p then mark else 0 := by
    have h := project_mark cols p col hcol (decide (agreeAbove first key p) && first.testBit p)
    by_cases he : agreeAbove first key p <;> cases hbit : first.testBit p <;> simpa [cmp, he, mark, hbit] using h
  refine ⟨?_, ?_⟩
  · rw [show rowCare (insert query keys) key = fun q => rowCare keys key q ^^ test q from funext hc,
      project_xor, htest]
  · rw [show rowBranch (insert query keys) key = fun q => rowBranch keys key q ^^ cmp q from funext hb,
      project_xor, hcmp]

private theorem pack_xor_map {α : Type*} (r : ℕ) (hr : 0 < r)
    (xs : List α) (left right : α → ℕ)
    (hl : ∀ x ∈ xs, left x < 2 ^ r) (hh : ∀ x ∈ xs, right x < 2 ^ r) :
    pack r (xs.map (fun x => left x ^^^ right x)) =
      pack r (xs.map left) ^^^ pack r (xs.map right) := by
  rw [pack_xor r hr _ _ (by simp)]
  · congr 1
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq, true_and]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
        (fun y hy => hh y (List.mem_cons_of_mem x hy))
  · simpa using hl
  · simpa using hh

open Classical in
/-- One packed column XOR gives every existing row its new trie care bit.
The branch matrix changes by that same word when the old group takes branch one. -/
theorem patch_packed_old_rows {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys)
    (rows columns : List ℕ) (r col : ℕ)
    (hk : ∀ k ∈ rows, k ∈ keys) (hwidth : columns.length ≤ r) (hcr : col < r)
    (hcol : ∀ i, columns[i]? = some (branchBit query first) ↔ i = col) :
    let p := branchBit query first
    let mark := pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0))
    pack r (rows.map (fun k => project columns (rowCare (insert query keys) k))) =
        pack r (rows.map (fun k => project columns (rowCare keys k))) ^^^ mark ∧
      pack r (rows.map (fun k => project columns (rowBranch (insert query keys) k))) =
        pack r (rows.map (fun k => project columns (rowBranch keys k))) ^^^
          (if first.testBit p then mark else 0) := by
  intro p mark
  have hr : 0 < r := by omega
  let flag := fun k => if agreeAbove first k p then 2 ^ col else 0
  have hf (x : ℕ) (_ : x ∈ rows) : flag x < 2 ^ r := by
    unfold flag
    split
    · exact Nat.pow_lt_pow_right (by decide) hcr
    · exact Nat.two_pow_pos r
  have project_fit (f : ℕ → Bool) : project columns f < 2 ^ r :=
    (project_bound columns f).trans_le (Nat.pow_le_pow_right (by decide) hwidth)
  constructor
  · rw [← pack_xor_map r hr rows (fun k => project columns (rowCare keys k)) flag
      (fun k _ => project_fit _) hf]
    congr 1
    exact List.map_congr_left (fun k hmem =>
      (patch_projected_old_row ha hx (hk k hmem) columns col hcol).1)
  · cases hbit : first.testBit p with
    | false =>
      simp [hbit]
      congr 1
      apply List.map_congr_left
      intro k hmem
      simpa [hbit, p] using (patch_projected_old_row ha hx (hk k hmem) columns col hcol).2
    | true =>
      simp only [hbit, if_true]
      rw [← pack_xor_map r hr rows (fun k => project columns (rowBranch keys k)) flag
        (fun k _ => project_fit _) hf]
      congr 1
      apply List.map_congr_left
      intro k hmem
      simpa [hbit, flag, p] using (patch_projected_old_row ha hx (hk k hmem) columns col hcol).2

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

/-- Replace every cared-for bit at or below the pivot by a wildcard.
The remaining masked tests match exactly the selected prefix block. -/
theorem prefix_row_match {keys : Finset ℕ} {first key p : ℕ} {cols : List ℕ}
    (hc : Covers keys cols) (hf : first ∈ keys) (hk : key ∈ keys) :
    rowMatches (project cols first.testBit) (project cols (rowBranch keys key))
        (project cols (fun i => decide (p < i) && rowCare keys key i)) ↔
      agreeAbove first key p := by
  rw [rowMatches_iff, agreesAbove_iff_cared_bits hf hk]
  constructor
  · intro matched i hi care
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hc key hk i care)
    have hbit := matched j
    simp only [project_bit, hj, Option.map_some, Option.getD_some] at hbit
    have hcare : rowCare keys key i = true := decide_eq_true care
    simpa [hi, hcare, rowBranch] using hbit
  · intro matchPrefix j hj
    simp only [project_bit] at hj ⊢
    rcases h : cols[j]? with _ | i
    · simp [h] at hj
    · simp only [h, Option.map_some, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      simpa [h, rowBranch, hj.2] using matchPrefix i hj.1 (of_decide_eq_true hj.2)

/-- In sorted column order, the raw prefix filter is one contiguous
mask on the projected row. -/
theorem project_above_pivot {cols : List ℕ} (p col : ℕ) (f : ℕ → Bool)
    (hord : ∀ j i, cols[j]? = some i → (p < i ↔ col < j)) :
    project cols (fun i => decide (p < i) && f i) =
      keepAtOrAbove (col + 1) (project cols f) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [keepAtOrAbove, Nat.testBit_xor, keepBelow, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, project_bit]
  rcases h : cols[j]? with _ | i
  · simp
  · simp only [Option.map_some, Option.getD_some, hord j i h]
    by_cases hj : col < j
    · simp [hj, show ¬ j < col + 1 by omega]
    · simp [hj, show j < col + 1 by omega]

/-- The selected raw position and its index determine the same strict
upper range in a sorted array of distinct significant positions. -/
theorem above_pivot_iff_index {cols : List ℕ} {p col : ℕ}
    (hs : cols.Pairwise (· < ·)) (hp : cols[col]? = some p)
    {j i : ℕ} (hj : cols[j]? = some i) :
    p < i ↔ col < j := by
  obtain ⟨hcol, hpos⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hrow, hraw⟩ := List.getElem?_eq_some_iff.mp hj
  have hs' := List.pairwise_iff_getElem.mp hs
  constructor
  · intro h
    by_contra! hle
    rcases Nat.lt_or_eq_of_le hle with hlt | he
    · have hreverse := hs' j col hrow hcol hlt
      rw [hraw, hpos] at hreverse
      omega
    · subst j
      have he := Option.some.inj (hp.symm.trans hj)
      omega
  · intro h
    rw [← hpos, ← hraw]
    exact hs' col j hcol hrow h

private theorem zipWith_mapped_rows {α β γ δ : Type*} (op : β → γ → δ)
    (f : α → β) (g : α → γ) (rows : List α) :
    (rows.map f).zipWith op (rows.map g) = rows.map (fun k => op (f k) (g k)) := by
  induction rows with
  | nil => rfl
  | cons k rows ih => simp [ih]

/-- One parallel wildcard match produces the guard bits for the whole
prefix block. Shifting the result down turns it into the update mask. -/
theorem prefix_update_mask {keys : Finset ℕ} {first p : ℕ}
    (rows columns : List ℕ) (r col : ℕ) (hc : Covers keys columns)
    (hf : first ∈ keys) (hk : ∀ k ∈ rows, k ∈ keys) (hr : 0 < r)
    (hwidth : columns.length < r) (hcol : col < r)
    (hord : ∀ j i, columns[j]? = some i → (p < i ↔ col < j)) :
    let q := project columns first.testBit
    let b := rows.map (fun k => project columns (rowBranch keys k))
    let c := rows.map (fun k => keepAtOrAbove (col + 1) (project columns (rowCare keys k)))
    let rep := ones r rows.length
    let g := guards r rows.length
    let dif := ((q * rep) ^^^ pack r b) &&& pack r c
    let mask := (((dif + g) - rep) ^^^ g) &&& g
    mask >>> (r - 1 - col) =
      pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0)) := by
  intro q b c rep g dif mask
  have hfit (f : ℕ → Bool) : project columns f < 2 ^ (r - 1) :=
    (project_bound columns f).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbs : ∀ x ∈ b, x < 2 ^ (r - 1) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hfit _
  have hcs : ∀ x ∈ c, x < 2 ^ (r - 1) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [← project_above_pivot p col _ hord]
    exact hfit _
  have stepMatch := match_mask r q b c hr (by simp [b, c]) (hfit _) hbs hcs
  dsimp only at stepMatch
  have hmask :
      mask = pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0)) := by
    have he : b.zipWith (fun x y => if rowMatches q x y then 2 ^ (r - 1) else 0) c =
        rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0) := by
      dsimp only [b, c]
      rw [zipWith_mapped_rows]
      apply List.map_congr_left
      intro k hmem
      rw [← project_above_pivot p col _ hord]
      simp [q, prefix_row_match hc hf (hk k hmem)]
    rw [he] at stepMatch
    simpa [mask, dif, g, rep, b] using stepMatch
  rw [hmask]
  have hd : ∀ x ∈ rows.map (fun k => if agreeAbove first k p then 2 ^ (r - 1) else 0),
      2 ^ (r - 1 - col) ∣ x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    split
    · exact pow_dvd_pow _ (by omega)
    · exact dvd_zero _
  have hshift := pack_band_shr r (r - 1 - col) 0 _ hd
  simp only [Nat.shiftLeft_zero, List.map_map] at hshift
  rw [hshift]
  congr 1
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp_apply]
  split
  · rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
    congr 1
    omega
  · simp

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

theorem unique_pivot_index {columns : List ℕ} {p col : ℕ}
    (hs : columns.Pairwise (· < ·)) (hp : columns[col]? = some p) :
    ∀ j, columns[j]? = some p ↔ j = col := by
  intro j
  constructor
  · intro hj
    have h₁ := above_pivot_iff_index hs hp hj
    have h₂ := above_pivot_iff_index hs hj hp
    omega
  · rintro rfl
    exact hp

private theorem new_row_care_xor {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (i : ℕ) :
    let p := branchBit query first
    rowCare (insert query keys) query i =
      (decide (i = p) ^^ (decide (p < i) && rowCare keys first i)) := by
  intro p
  have h := (insert_new_row_bits (i := i) ha hx).1
  by_cases hi : i = p
  · subst i
    simpa [p] using h
  · simpa [p, hi] using h

private theorem new_row_branch_xor {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (i : ℕ) :
    let p := branchBit query first
    rowBranch (insert query keys) query i =
      ((decide (i = p) && query.testBit p) ^^ (decide (p < i) && rowBranch keys first i)) := by
  intro p
  have h := (insert_new_row_bits (i := i) ha hx).2
  by_cases hi : i = p
  · subst i
    simpa [p] using h
  · simpa [p, hi] using h

/-- The new row is the matched row above the pivot, plus its own direction
at the pivot. Every column below the pivot remains a wildcard. -/
theorem project_new_row {keys : Finset ℕ} {query first : ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (columns : List ℕ) (col : ℕ)
    (hcol : ∀ i, columns[i]? = some (branchBit query first) ↔ i = col)
    (hs : columns.Pairwise (· < ·)) :
    let p := branchBit query first
    project columns (rowCare (insert query keys) query) =
        2 ^ col ^^^ keepAtOrAbove (col + 1) (project columns (rowCare keys first)) ∧
      project columns (rowBranch (insert query keys) query) =
        (if query.testBit p then 2 ^ col else 0) ^^^
          keepAtOrAbove (col + 1) (project columns (rowBranch keys first)) := by
  intro p
  have horder j i (h : columns[j]? = some i) : p < i ↔ col < j :=
    above_pivot_iff_index hs ((hcol col).mpr rfl) h
  have haCare : project columns (fun i => decide (i = p)) = 2 ^ col := by
    simpa using (project_mark columns p col hcol true)
  have haBranch := project_mark columns p col hcol (query.testBit p)
  have hcare := funext (new_row_care_xor ha hx)
  have hbranch := funext (new_row_branch_xor ha hx)
  constructor
  · rw [hcare, project_xor, haCare, project_above_pivot p col _ horder]
  · rw [hbranch, project_xor, haBranch, project_above_pivot p col _ horder]

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem pack_get_field (r : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hx : ∀ x ∈ xs, x < 2 ^ r) :
    (pack r xs >>> (r * i)) &&& (2 ^ r - 1) = xs[i] := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hj : j < r
  · simp only [hj, decide_true, Bool.and_true]
    rw [pack_testBit r xs hx i j hj, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hpow := (hx _ (List.getElem_mem hi)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
    rw [Nat.testBit_lt_two_pow hpow]
    simp [hj]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

set_option maxHeartbeats 2000000 in
theorem constructInsertedRow_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} {query first : ℕ} (ha : Matches keys query first) (hx : query ∉ keys)
    (rows columns : List ℕ) (r col i : ℕ) (hi : i < rows.length) (hfirst : rows[i] = first)
    (hcol : columns[col]? = some (branchBit query first)) (hsort : columns.Pairwise (· < ·))
    (hwidth : columns.length < r) (hrw : r ≤ w) (hfit : r * rows.length ≤ w) :
    let W := BitVec.ofNat w
    let b := rows.map (fun x => project columns (rowBranch keys x))
    let c := rows.map (fun x => project columns (rowCare keys x))
    let dir := if query.testBit (branchBit query first) then 1 else 0
    let start := m.putWords 0 [pack r c, pack r b, r * i, r, col, dir]
    let out := run junk constructInsertedRow ω ⟨0, start, .running⟩ 18
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W (project columns (rowCare (insert query keys) query))) ∧
      out.mem.regs 1 = .word (W (project columns (rowBranch (insert query keys) query))) := by
  intro W b c dir start out
  let s := r * i
  let cb := project columns (rowCare keys first)
  let bb := project columns (rowBranch keys first)
  let dm := 2 ^ (col + 1) - 1
  have hcp : col < columns.length := (List.getElem?_eq_some_iff.mp hcol).1
  have hw : 0 < w := by omega
  have hr : r < 2 ^ w := hrw.trans_lt Nat.lt_two_pow_self
  have hp : col < 2 ^ w := (show col ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hs : s < 2 ^ w := (show s ≤ w from
    (Nat.mul_le_mul_left r hi.le).trans hfit).trans_lt Nat.lt_two_pow_self
  have hrow (f : ℕ → Bool) : project columns f < 2 ^ r :=
    (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hwidth.le)
  have fits (f : ℕ → ℕ → Bool) : ∀ x ∈ rows.map (fun k => project columns (f k)), x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hrow _
  have total (f : ℕ → ℕ → Bool) : pack r (rows.map (fun k => project columns (f k))) < 2 ^ w :=
    (pack_bound _ _ (fits f)).trans_le (Nat.pow_le_pow_right (by decide) (by simpa using hfit))
  have hrowmask : (1#w <<< (W r).toNat) - 1#w = W (2 ^ r - 1) :=
    word_mask w r hw hr
  have getC : (W (pack r c) >>> (W s).toNat) &&& W (2 ^ r - 1) = W cb := by
    rw [word_shr w (pack r c) s (total _) hs, ← BitVec.ofNat_and]
    exact congrArg W (by
      have he := pack_get_field r c i (by simpa [c] using hi) (fits _)
      simpa [c, cb, s, hfirst] using he)
  have getB : (W (pack r b) >>> (W s).toNat) &&& W (2 ^ r - 1) = W bb := by
    rw [word_shr w (pack r b) s (total _) hs, ← BitVec.ofNat_and]
    exact congrArg W (by
      have he := pack_get_field r b i (by simpa [b] using hi) (fits _)
      simpa [b, bb, s, hfirst] using he)
  have hpiv : 1#w <<< (W col).toNat = W (2 ^ col) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using word_shl w 1 col hp
  have hbelow : (W (2 ^ col) <<< (1#w).toNat) - 1#w = W dm := by
    have hfit1 := Nat.one_lt_two_pow hw.ne'
    rw [show (1#w) = W 1 from rfl, word_shl w _ 1 hfit1]
    dsimp only [W, dm]
    rw [Nat.shiftLeft_eq, ← Nat.pow_succ, BitVec.ofNat_sub_ofNat_of_le _ _ hfit1 (Nat.two_pow_pos _)]
  have hhigh (x : ℕ) : W x ^^^ (W x &&& W dm) = W (keepAtOrAbove (col + 1) x) := by
    dsimp only [W, dm, keepAtOrAbove, keepBelow]
    rw [← BitVec.ofNat_and, ← BitVec.ofNat_xor]
  have hdir : W (2 ^ col) * W dir = W (if query.testBit (branchBit query first) then 2 ^ col else 0) := by
    unfold dir
    split <;> simp [W]
  obtain ⟨hcnew, hbnew⟩ := project_new_row ha hx columns col (unique_pivot_index hsort hcol) hsort
  dsimp only [W, s] at hrowmask getC getB hpiv hbelow hhigh hdir
  simp [out, start, W, run, Function.iterate_succ_apply', step, constructInsertedRow,
    Mem.putWords, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor,
    -BitVec.ofNat_pow]
  rw [hrowmask, getC, getB, hpiv, hbelow, hhigh, hhigh, hdir, ← BitVec.ofNat_xor,
    ← BitVec.ofNat_xor, hcnew, hbnew]
  exact ⟨rfl, rfl⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

theorem SlottedKeyBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) (he : n.heap = m.heap) :
    SlottedKeyBlock n addr slots keys := ⟨by rw [he]; exact h.contents, h.distinct, h.wordFit⟩

theorem SlottedKeyBlock.length_eq {w : ℕ} {m : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) : slots.length = keys.length := by
  obtain ⟨_, _, _, hl⟩ := h.contents
  exact hl.length_eq

/-- Decode a rank's slot and load its full key. Input registers 0, 1, 2,
and 3 hold the zero-based rank, packed slot list, width, and block pointer. -/
def readSlottedKey : Program :=
  [.bin .mul 4 0 2, .bin .shr 4 1 4, .const 5 1, .bin .shl 6 5 2,
   .bin .sub 6 6 5, .bin .and 4 4 6, .load 0 3 4, .halt]

theorem readSlottedKey_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots keys : List ℕ) (s i : ℕ) (hi : i < keys.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (h : SlottedKeyBlock m addr slots keys)
    (hiReg : m.regs 0 = .word (BitVec.ofNat w i))
    (hslots : m.regs 1 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 2 = .word (BitVec.ofNat w s)) (hptr : m.regs 3 = .ptr addr) :
    let out := run junk readSlottedKey ω ⟨0, m, .running⟩ 8
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (BitVec.ofNat w keys[i]) := by
  intro out
  let W := BitVec.ofNat w
  obtain ⟨block, hheap, _, hmap⟩ := h.contents
  have hil : i < slots.length := hmap.length_eq.symm ▸ hi
  obtain ⟨hsize, hread⟩ := hmap.get hil hi
  change slots[i] < block.size at hsize
  change block.data slots[i] = .word (W keys[i]) at hread
  have hprod : s ≤ s * slots.length := by simpa using Nat.mul_le_mul_left s (show 1 ≤ slots.length by omega)
  have hsw : s ≤ w := hprod.trans hfit
  have hpos : 0 < w := hs.trans_le hsw
  have hsword : s < 2 ^ w := hsw.trans_lt Nat.lt_two_pow_self
  have hbitpos : s * i < 2 ^ w :=
    ((Nat.mul_le_mul_left _ hil.le).trans hfit).trans_lt Nat.lt_two_pow_self
  have hpacked : pack s slots < 2 ^ w :=
    (pack_bound s slots hslot).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hiFit : slots[i] < 2 ^ w :=
    (hslot _ (List.getElem_mem hil)).trans_le (Nat.pow_le_pow_right (by decide) hsw)
  have hidx : (W slots[i]).toNat = slots[i] := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiFit]
  have hmul : W i * W s = W (s * i) := by rw [Nat.mul_comm s i]; exact BitVec.ofNat_mul_ofNat _ _
  have hshr : W (pack s slots) >>> (W (s * i)).toNat = W (pack s slots >>> (s * i)) :=
    word_shr w _ _ hpacked hbitpos
  have hmask : 1#w <<< (W s).toNat - 1#w = W (2 ^ s - 1) := word_mask w s hpos hsword
  have hfield : W (pack s slots >>> (s * i)) &&& W (2 ^ s - 1) = W slots[i] := by
    rw [← BitVec.ofNat_and, pack_get_field s slots i hil hslot]
  dsimp only [W] at hmul hshr hmask hfield hidx hread
  simp [out, run, Function.iterate_succ_apply', readSlottedKey, step, Mem.setReg, Function.update,
    BinOp.eval, hiReg, hslots, hwidth, hptr, hheap, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    -BitVec.toNat_shiftLeft, -BitVec.toNat_sub, hmul, hshr, hmask, hfield, hidx, hsize, hread]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def headerCellHeap {w : ℕ} (head : Block w) (i : ℕ) (v : Val w) : Block w :=
  { head with data := Function.update head.data i v }

private theorem commitHeaderCell_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr i : ℕ) (hheap : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr)
    (hi : i < head.size) (hfit : i < 2 ^ w) (hown : head.callerOwned = false) :
    let a := m.setReg 7 (.word (BitVec.ofNat w i))
    let B := headerCellHeap head i (m.regs (40 + i))
    run junk (commitHeaderCell i) ω ⟨0, m, .running⟩ 3 =
      ⟨2, {a with heap := Function.update a.heap addr (some B)}, .halted⟩ := by
  have hne : 40 + i ≠ 7 := by omega
  simp [run, Function.iterate_succ_apply', step, commitHeaderCell, hptr, hheap, hown, hi,
    hne, Mem.setReg, Function.update, headerCellHeap, Nat.mod_eq_of_lt hfit]

private theorem commitHeaderCell_closed (i : ℕ) : ClosedFragment (commitHeaderCell i) := by
  intro pc hp
  have hpc : pc < 3 := hp
  interval_cases pc <;> simp [commitHeaderCell, Instr.inside]

private theorem commitHeaderCell_private (i : ℕ) : PrivateRegister (commitHeaderCell i) 32 := by
  intro ins hi
  simp [commitHeaderCell] at hi
  rcases hi with rfl | rfl | rfl <;> simp [Instr.destination]

attribute [local irreducible] run

private theorem commitHeader_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr start n : ℕ)
    (hh : m.heap addr = some head) (hp : m.regs 8 = .ptr addr) (hr : m.regs 32 ≠ .word 0)
    (hown : head.callerOwned = false) (hsize : start + n ≤ head.size) (hfit : start + n ≤ 2 ^ w) :
    ∃ out B, FragmentSequenceTrace junk ω 32 (commitHeaderStages start n) (3 * n) m out ∧
      out.heap addr = some B ∧ B.size = head.size ∧ B.callerOwned = head.callerOwned ∧
      (∀ i, B.data i = if start ≤ i ∧ i < start + n then m.regs (40 + i) else head.data i) ∧
      (∀ j, j ≠ addr → out.heap j = m.heap j) ∧ out.next = m.next ∧ out.coin = m.coin := by
  induction n generalizing m head start with
  | zero =>
    exact ⟨m, head, .nil _, hh, rfl, rfl, fun i => by simp, fun _ _ => rfl, rfl, rfl⟩
  | succ n ih =>
    let H := headerCellHeap head start (m.regs (40 + start))
    let a := {m.setReg 7 (.word (BitVec.ofNat w start)) with
      heap := Function.update m.heap addr (some H)}
    have ha : run junk (commitHeaderCell start) ω ⟨0, m, .running⟩ 3 = ⟨2, a, .halted⟩ :=
      commitHeaderCell_correct junk ω m head addr start hh hp (by omega) (by omega) hown
    have haHeap : a.heap addr = some H := by simp [a]
    have haPtr : a.regs 8 = .ptr addr := by simpa [a, Mem.setReg, Function.update] using hp
    have haRet : a.regs 32 ≠ .word 0 := by simpa [a, Mem.setReg, Function.update] using hr
    have hHOwn : H.callerOwned = false := hown
    have hHSize : start + 1 + n ≤ H.size := by change start + 1 + n ≤ head.size; omega
    obtain ⟨out, B, tr, hOut, hBSize, hBOwn, hData, hHeap, hNext, hCoin⟩ :=
      ih a H (start + 1) haHeap haPtr haRet hHOwn hHSize (by omega)
    have htrace : FragmentSequenceTrace junk ω 32
        (commitHeaderCell start :: commitHeaderStages (start + 1) n) (3 + 3 * n) m out := by
      refine .cons (by simp [commitHeaderCell]) (commitHeaderCell_closed _) (commitHeaderCell_private _) hr
        (congrArg Config.status ha) ?_
      rw [ha]
      exact tr
    refine ⟨out, B, ?_, hOut, hBSize, hBOwn, ?_, ?_, hNext, hCoin⟩
    · simpa only [commitHeaderStages, Nat.mul_succ, Nat.add_comm] using htrace
    · intro i
      rw [hData]
      by_cases hIn : start + 1 ≤ i ∧ i < start + 1 + n
      · have hm : start ≤ i ∧ i < start + (n + 1) := by omega
        rw [if_pos hIn, if_pos hm]
        simp [a, Mem.setReg, Function.update, show 40 + i ≠ 7 by omega]
      · by_cases he : i = start
        · have hm : start ≤ i ∧ i < start + (n + 1) := by omega
          rw [if_neg hIn, if_pos hm]
          simp [H, headerCellHeap, he]
        · have hm : ¬ (start ≤ i ∧ i < start + (n + 1)) := by omega
          rw [if_neg hIn, if_neg hm]
          simp [H, headerCellHeap, he]
    · intro j hj
      rw [hHeap j hj]
      simp [a, hj]

/-- The fixed-length writeback takes 61 instructions and preserves the
heap outside the header block, total space, allocator and coin cursor. -/
theorem commitSlottedHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr : ℕ) (hword : 5 ≤ w) (hsize : 20 ≤ head.size)
    (hh : m.heap addr = some head) (hown : head.callerOwned = false)
    (hptr : m.regs 8 = .ptr addr) (hret : m.regs 32 ≠ .word 0) :
    let out := run junk commitSlottedHeader ω ⟨0, m, .running⟩ 61
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ B, out.mem.heap addr = some B ∧ B.size = head.size ∧ B.callerOwned = false ∧
        (∀ i, i < 20 → B.data i = m.regs (40 + i)) := by
  intro out
  have hfit : 20 ≤ 2 ^ w :=
    (show 20 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hword)
  obtain ⟨mem, B, tr, hMem, hSize, hOwn, hData, hHeap, hNext, hCoin⟩ :=
    commitHeader_trace junk ω m head addr 0 20 hh hptr hret hown hsize hfit
  have hOut : out = ⟨(linkSequence 32 0 (commitHeaderStages 0 20)).length, mem, .halted⟩ :=
    tr.halt junk ω 32
  rw [hOut]
  refine ⟨rfl, hNext, hCoin, ?_, hHeap, B, hMem, hSize, hOwn.trans hown, ?_⟩
  · unfold Mem.space
    rw [hNext]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : i = addr
    · subst i
      simp [hMem, hh, hSize, hOwn]
    · rw [hHeap _ he]
  · intro i hi
    simpa [hi] using hData i

/-- The staged values are the precise fields required by the ordinary
heap-node lookup and rank entry points. -/
structure SlottedHeaderStaging {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys slots : List ℕ) (keyAddr r s : ℕ) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  rows : WordBundle m 51 (fixedMatchWords keys L.positions r)
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)
  keysPtr : m.regs 57 = .ptr keyAddr
  slotWord : m.regs 58 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)

/-- Commit a staged mutable node representation. A subsequent call
to either query entry point can read this exact header from the heap. -/
theorem commitSlottedNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ) (addr keyAddr r s : ℕ)
    (hword : 5 ≤ w) (hsize : 20 ≤ head.size) (hh : m.heap addr = some head)
    (hown : head.callerOwned = false) (hsep : keyAddr ≠ addr)
    (hkey : SlottedKeyBlock m keyAddr slots keys) (hptr : m.regs 8 = .ptr addr)
    (hret : m.regs 32 ≠ .word 0) (hstage : SlottedHeaderStaging m L keys slots keyAddr r s) :
    let out := run junk commitSlottedHeader ω ⟨0, m, .running⟩ 61
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      ∃ B, SlottedHeapNode out.mem addr keyAddr L keys slots r s B := by
  intro out
  obtain ⟨hHalt, hNext, hCoin, hSpace, hOther, B, hB, hBSize, _, hData⟩ :=
    commitSlottedHeader_correct junk ω m head addr hword hsize hh hown hptr hret
  refine ⟨hHalt, hNext, hCoin, hSpace, B, hB, by simpa [hBSize] using hsize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [hData _ (by omega), hstage.first i hi]
  · intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [hData _ (by omega), show 40 + (5 + i) = 45 + i by omega, hstage.second i hi]
  · intro i hi
    have h5 : i < 5 := by simpa [fixedMatchWords] using hi
    rw [hData _ (by omega), show 40 + (11 + i) = 51 + i by omega, hstage.rows i hi]
  · exact (hData 16 (by decide)).trans hstage.mask
  · exact (hData 17 (by decide)).trans hstage.keysPtr
  · exact (hData 18 (by decide)).trans hstage.slotWord
  · exact (hData 19 (by decide)).trans hstage.slotWidth
  · refine ⟨?_, hkey.distinct, hkey.wordFit⟩
    rw [hOther _ hsep]
    exact hkey.contents

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

private def fillKeySlot {w : ℕ} (B : Block w) (slot key : ℕ) : Block w :=
  { B with data := Function.update B.data slot (.word (BitVec.ofNat w key)) }

private def updateKeyBlock {w : ℕ} (m : Mem w) (addr : ℕ) (B : Block w) (slot key : ℕ) : Mem w :=
  { m with heap := Function.update m.heap addr (some (fillKeySlot B slot key)) }

private theorem updateKeyBlock_space {w : ℕ} (m : Mem w) (addr : ℕ) (B : Block w) (slot key : ℕ)
    (h : m.heap addr = some B) : (updateKeyBlock m addr B slot key).space = m.space := by
  unfold Mem.space
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = addr
  · subst i
    simp [updateKeyBlock, fillKeySlot, h]
  · simp [updateKeyBlock, hi]

private theorem old_slots_after_write {w : ℕ} (B : Block w) (slot key : ℕ)
    {slots keys : List ℕ} (h : List.Forall₂ (fun s k => s < B.size ∧ B.data s = .word (BitVec.ofNat w k))
      slots keys) (hn : slot ∉ slots) :
    List.Forall₂ (fun s k => s < (fillKeySlot B slot key).size ∧
      (fillKeySlot B slot key).data s = .word (BitVec.ofNat w k)) slots keys := by
  induction h with
  | nil => exact .nil
  | @cons s k xs ys hsk hrest ih =>
    simp only [List.mem_cons, not_or] at hn
    exact .cons ⟨hsk.1, by simpa [fillKeySlot, Ne.symm hn.1] using hsk.2⟩ (ih hn.2)

private theorem append_slot_rows {α β : Type*} {R : α → β → Prop}
    {a b : List α} {c d : List β} (h₁ : List.Forall₂ R a c) (h₂ : List.Forall₂ R b d) :
    List.Forall₂ R (a ++ b) (c ++ d) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

private theorem attach_key_to_row {w : ℕ} {m : Mem w} {addr : ℕ} {B : Block w}
    {ls hs lk hk : List ℕ} {slot key : ℕ} (h : SlottedKeyBlock m addr (ls ++ hs) (lk ++ hk))
    (hblock : m.heap addr = some B) (hleft : ls.length = lk.length)
    (hsize : slot < B.size) (hfree : slot ∉ ls ++ hs) (hkey : key < 2 ^ w) :
    SlottedKeyBlock (updateKeyBlock m addr B slot key) addr (ls ++ slot :: hs) (lk ++ key :: hk) := by
  obtain ⟨B', hB', hown, hmap⟩ := h.contents
  have hb : B = B' := Option.some.inj (hblock.symm.trans hB')
  subst B'
  have hl : List.Forall₂ (fun s k => s < B.size ∧ B.data s = .word (BitVec.ofNat w k)) ls lk := by
    simpa only [← hleft, List.take_left] using List.forall₂_take_append (ls ++ hs) lk hk hmap
  have hh : List.Forall₂ (fun s k => s < B.size ∧ B.data s = .word (BitVec.ofNat w k)) hs hk := by
    simpa only [← hleft, List.drop_left] using List.forall₂_drop_append (ls ++ hs) lk hk hmap
  have hf : slot ∉ ls ∧ slot ∉ hs := by simpa using hfree
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fillKeySlot B slot key, by simp [updateKeyBlock], hown, ?_⟩
    exact append_slot_rows (old_slots_after_write B slot key hl hf.1)
      (.cons ⟨hsize, by simp [fillKeySlot]⟩ (old_slots_after_write B slot key hh hf.2))
  · have hperm : (ls ++ slot :: hs).Perm (slot :: (ls ++ hs)) :=
      List.perm_middle
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hfree, h.distinct⟩)
  · intro x hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h.wordFit x (List.mem_append_left _ hm)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hkey
      · exact h.wordFit x (List.mem_append_right _ hm)

private theorem writeFusionSlot_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (B : Block w) (slot key : ℕ) (hb : m.heap addr = some B) (ho : B.callerOwned = false)
    (hs : slot < B.size) (hfit : slot < 2 ^ w) (hslot : m.regs 3 = .word (BitVec.ofNat w slot))
    (hptr : m.regs 10 = .ptr addr) (hkey : m.regs 11 = .word (BitVec.ofNat w key)) :
    run junk writeFusionSlot ω ⟨0, m, .running⟩ 2 =
      ⟨1, updateKeyBlock m addr B slot key, .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, writeFusionSlot, hb, ho, hs, hslot, hptr, hkey,
    Nat.mod_eq_of_lt hfit, updateKeyBlock, fillKeySlot]

attribute [local irreducible] run

set_option maxHeartbeats 1400000 in
/-- Insert one rank using a spare physical slot and a packed slot list.
Only one heap cell changes, and allocation and space are preserved. -/
theorem insertSlottedKey_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (B : Block w) (ls hs lk hk : List ℕ) (s slot key : ℕ)
    (h : SlottedKeyBlock m addr (ls ++ hs) (lk ++ hk))
    (hblock : m.heap addr = some B) (hleft : ls.length = lk.length)
    (hsize : slot < B.size) (hfree : slot ∉ ls ++ hs) (hkey : key < 2 ^ w)
    (hsw : 0 < s) (hfit : s * (ls ++ slot :: hs).length ≤ w)
    (hl : ∀ i ∈ ls, i < 2 ^ s) (hh : ∀ i ∈ hs, i < 2 ^ s) (hslot : slot < 2 ^ s)
    (hptr : m.regs 10 = .ptr addr) (hinput : m.regs 11 = .word (BitVec.ofNat w key))
    (hret : m.regs 12 ≠ .word 0) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [pack s (ls ++ hs), s * ls.length, s, slot]
    let out := run junk insertSlottedKey ω ⟨0, start, .running⟩ 13
    out.status = .halted ∧ out.mem.regs 0 = .word (W (pack s (ls ++ slot :: hs))) ∧
      SlottedKeyBlock out.mem addr (ls ++ slot :: hs) (lk ++ key :: hk) ∧
      out.mem.space = m.space ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      (∀ j, j ≠ addr → out.mem.heap j = m.heap j) := by
  intro W start out
  let a := run junk insertPackedRow ω ⟨0, start, .running⟩ 10
  have ha : a.status = .halted ∧ a.mem.regs 0 = .word (W (pack s (ls ++ slot :: hs))) ∧
      a.mem.heap = m.heap ∧ a.mem.next = m.next ∧ a.mem.coin = m.coin :=
    insertPackedRow_correct junk ω m s ls hs slot hsw hfit hl hh
  obtain ⟨haH, haR, haM, haN, haC⟩ := ha
  have haHigh : ∀ j, 7 ≤ j → a.mem.regs j = start.regs j :=
    fun j hj => run_preserves_high junk ω (show writesBelow insertPackedRow 7 = true by decide)
      ⟨0, start, .running⟩ 10 j hj
  have haSlot : a.mem.regs 3 = .word (W slot) := by
    have hPriv := (checkLinkedFragment_sound
      (show checkLinkedFragment insertPackedRow 3 = true by decide)).2
    change (run junk insertPackedRow ω ⟨0, start, .running⟩ 10).mem.regs 3 = _
    rw [run_private_register junk ω hPriv]
    simp [start, W, Mem.putWords, Mem.setReg, Function.update]
  have haP : a.mem.regs 10 = .ptr addr := by
    rw [haHigh _ (by decide)]
    simpa [start, Mem.putWords, Mem.setReg, Function.update] using hptr
  have haKey : a.mem.regs 11 = .word (W key) := by
    rw [haHigh _ (by decide)]
    simpa [start, W, Mem.putWords, Mem.setReg, Function.update] using hinput
  have hsr : start.regs 12 ≠ .word 0 := by
    simpa [start, Mem.putWords, Mem.setReg, Function.update] using hret
  have har : a.mem.regs 12 ≠ .word 0 := by rw [haHigh _ (by decide)]; exact hsr
  have hsw' : s ≤ w := (show s ≤ s * (ls ++ slot :: hs).length by
    simpa using Nat.mul_le_mul_left s (show 1 ≤ (ls ++ slot :: hs).length by simp; omega)).trans hfit
  have hslotFit : slot < 2 ^ w := hslot.trans_le (Nat.pow_le_pow_right (by decide) hsw')
  have hBlockA : a.mem.heap addr = some B := by rw [haM]; exact hblock
  have hOwn : B.callerOwned = false := by
    obtain ⟨B', hb, ho, _⟩ := h.contents
    have ht : B = B' := Option.some.inj (hblock.symm.trans hb)
    rw [ht, ho]
  let b := run junk writeFusionSlot ω ⟨0, a.mem, .running⟩ 2
  have hb : b = ⟨1, updateKeyBlock a.mem addr B slot key, .halted⟩ :=
    writeFusionSlot_correct junk ω a.mem addr B slot key hBlockA hOwn hsize hslotFit haSlot haP haKey
  obtain ⟨hc₁, hp₁⟩ := checkLinkedFragment_sound (show checkLinkedFragment insertPackedRow 12 = true by decide)
  obtain ⟨hc₂, hp₂⟩ := checkLinkedFragment_sound (show checkLinkedFragment writeFusionSlot 12 = true by decide)
  have trace : FragmentSequenceTrace junk ω 12 [insertPackedRow, writeFusionSlot] 12 start b.mem :=
    .cons (by decide) hc₁ hp₁ hsr haH
      (.cons (by decide) hc₂ hp₂ har (by change b.status = .halted; rw [hb]) (.nil _))
  have hout : out = ⟨(linkSequence 12 0 [insertPackedRow, writeFusionSlot]).length, b.mem, .halted⟩ :=
    trace.halt junk ω 12
  rw [hout, hb]
  have hcopy : SlottedKeyBlock a.mem addr (ls ++ hs) (lk ++ hk) := h.copy haM
  refine ⟨rfl, haR, attach_key_to_row hcopy hBlockA hleft hsize hfree hkey, ?_, haN, haC, ?_⟩
  · rw [updateKeyBlock_space _ _ _ _ _ hBlockA]
    unfold Mem.space
    rw [haN, haM]
  · intro j hj
    simp [updateKeyBlock, hj, haM]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

/-- Append the highest broadcast bit when increasing the row count. -/
theorem ones_succ_top (r n : ℕ) : ones r (n + 1) = ones r n + 2 ^ (r * n) := by
  change pack r (List.replicate (n + 1) 1) = _
  rw [List.replicate_add, pack_append]
  simp [pack, ones, Nat.add_comm]

theorem guards_eq_ones_shl (r n : ℕ) : guards r n = ones r n <<< (r - 1) := by
  unfold guards ones
  rw [Nat.shiftLeft_eq, Nat.mul_comm, pack_mul_map]
  simp

def afterLoadPreparedSlotInsertion {w : ℕ} (m : Mem w) : Mem w :=
  let a := (m.setReg 51 (m.regs 1)).setReg 52 (m.regs 0)
  let b := ((a.setReg 10 (m.regs 57)).setReg 11 (m.regs 61)).setReg 12 (.word 1)
  (((b.setReg 0 (m.regs 64)).setReg 1 (m.regs 63)).setReg 2 (m.regs 59)).setReg 3 (m.regs 62)

theorem loadPreparedSlotInsertion_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadPreparedSlotInsertion ω ⟨0, m, .running⟩ 10 =
      ⟨9, afterLoadPreparedSlotInsertion m, .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadPreparedSlotInsertion, afterLoadPreparedSlotInsertion,
    Mem.setReg, Function.update]

def afterInsertionStaging {w : ℕ} (m : Mem w) (r n : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := ((m.setReg 58 (m.regs 0)).setReg 8 (m.regs 60)).setReg 55 (m.regs 66)
  let b := ((a.setReg 4 (.word 1)).setReg 5 (.word (W (r * n)))).setReg 5 (.word (W (2 ^ (r * n))))
  let c := (b.setReg 53 (.word (W (ones r (n + 1))))).setReg 6 (.word (W (r - 1)))
  c.setReg 54 (.word (W (guards r (n + 1))))

set_option maxHeartbeats 1000000 in
theorem finishInsertionStaging_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (r n : ℕ) (hr : 0 < r) (hfit : r * (n + 1) ≤ w)
    (hn : m.regs 65 = .word (BitVec.ofNat w n)) (hwidth : m.regs 66 = .word (BitVec.ofNat w r))
    (hrep : m.regs 67 = .word (BitVec.ofNat w (ones r n))) :
    run junk finishInsertionStaging ω ⟨0, m, .running⟩ 10 =
      ⟨9, afterInsertionStaging m r n, .halted⟩ := by
  let W := BitVec.ofNat w
  have hrw : r ≤ w := by rw [Nat.mul_succ] at hfit; omega
  have hw : 0 < w := hr.trans_le hrw
  have hOne := Nat.one_lt_two_pow hw.ne'
  have hprod : r * n < 2 ^ w := by
    rw [Nat.mul_succ] at hfit
    exact (show r * n ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hgrad : r - 1 < 2 ^ w := ((Nat.sub_le r 1).trans hrw).trans_lt Nat.lt_two_pow_self
  have hmul : W n * W r = W (r * n) := by rw [Nat.mul_comm r n]; exact BitVec.ofNat_mul_ofNat _ _
  have htop : 1#w <<< (W (r * n)).toNat = W (2 ^ (r * n)) := by
    simpa only [Nat.shiftLeft_eq, one_mul] using word_shl w 1 (r * n) hprod
  have hsum : W (ones r n) + W (2 ^ (r * n)) = W (ones r (n + 1)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_add, ← ones_succ_top]
  have hcap : W r - 1#w = W (r - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ hOne hr
  have hguard : W (ones r (n + 1)) <<< (W (r - 1)).toNat = W (guards r (n + 1)) := by
    rw [word_shl w _ _ hgrad, guards_eq_ones_shl]
  dsimp only [W] at hmul htop hsum hcap hguard
  simp [run, Function.iterate_succ_apply', step, finishInsertionStaging, afterInsertionStaging,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, -BitVec.toNat_mul, -BitVec.toNat_sub,
    -BitVec.shiftLeft_add_distrib, hn, hwidth, hrep]
  rw [hmul, htop, hsum, hcap, hguard]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

theorem NodeInsertReady.copy {w : ℕ} {m a : Mem w} {L : ProjectionLayout}
    {addr keyAddr query slot r s count offset slotWord : ℕ}
    (h : NodeInsertReady m L addr keyAddr query slot r s count offset slotWord)
    (he : ∀ j, 40 ≤ j → a.regs j = m.regs j) :
    NodeInsertReady a L addr keyAddr query slot r s count offset slotWord := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [he _ (by omega)]; exact h.first i hi
  · intro i hi; rw [he _ (by omega)]; exact h.second i hi
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.keyPtr
  · rw [he _ (by decide)]; exact h.slotWidth
  · rw [he _ (by decide)]; exact h.headPtr
  · rw [he _ (by decide)]; exact h.key
  · rw [he _ (by decide)]; exact h.slotIndex
  · rw [he _ (by decide)]; exact h.splitOffset
  · rw [he _ (by decide)]; exact h.oldSlots
  · rw [he _ (by decide)]; exact h.rowCount
  · rw [he _ (by decide)]; exact h.rowWidth
  · rw [he _ (by decide)]; exact h.rowRepeat
  · rw [he _ (by decide)]; exact h.ret

attribute [local irreducible] run

set_option maxHeartbeats 2000000 in
/-- The two new row matrices and the prepared descriptor suffice to
finish insertion. The routine stores the full key once, then writes the
updated heap header that the normal lookup and rank entry points read. -/
theorem finishPreparedNodeInsert_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head block : Block w) (lk hk ls hs : List ℕ)
    (addr keyAddr query slot r s : ℕ)
    (hword : 5 ≤ w) (hhead : m.heap addr = some head) (hhsize : 20 ≤ head.size)
    (hown : head.callerOwned = false) (hsep : keyAddr ≠ addr)
    (hblock : m.heap keyAddr = some block)
    (hkeys : SlottedKeyBlock m keyAddr (ls ++ hs) (lk ++ hk))
    (hleft : ls.length = lk.length) (hspare : slot < block.size) (hfree : slot ∉ ls ++ hs)
    (hquery : query < 2 ^ w) (hsw : 0 < s) (hrw : 0 < r)
    (hfitS : s * (ls ++ slot :: hs).length ≤ w) (hfitR : r * (lk ++ query :: hk).length ≤ w)
    (hls : ∀ j ∈ ls, j < 2 ^ s) (hhs : ∀ j ∈ hs, j < 2 ^ s) (hslot : slot < 2 ^ s)
    (hprep : NodeInsertReady m L addr keyAddr query slot r s (lk ++ hk).length
      (s * ls.length) (pack s (ls ++ hs))) (hret : m.regs 32 ≠ .word 0)
    (hcare : m.regs 0 = .word (BitVec.ofNat w (pack r ((lk ++ query :: hk).map fun key =>
      FusionTrie.project L.positions (FusionTrie.rowCare (lk ++ query :: hk).toFinset key)))))
    (hbranch : m.regs 1 = .word (BitVec.ofNat w (pack r ((lk ++ query :: hk).map fun key =>
      FusionTrie.project L.positions (FusionTrie.rowBranch (lk ++ query :: hk).toFinset key))))) :
    ∃ out, FragmentSequenceTrace junk ω 68 finishPreparedNodeInsertStages 94 m out ∧
      out.next = m.next ∧ out.coin = m.coin ∧ out.space = m.space ∧
      ∃ B, SlottedHeapNode out addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s B := by
  let W := BitVec.ofNat w
  let n := (lk ++ hk).length
  let newKeys := lk ++ query :: hk
  let newSlots := ls ++ slot :: hs
  let C := pack r (newKeys.map fun key => FusionTrie.project L.positions (FusionTrie.rowCare newKeys.toFinset key))
  let D := pack r (newKeys.map fun key => FusionTrie.project L.positions (FusionTrie.rowBranch newKeys.toFinset key))
  have hn : newKeys.length = n + 1 := by simp [newKeys, n, Nat.add_assoc]
  have hw : 0 < w := by omega
  have hone : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] at h
    exact Nat.one_ne_zero h
  let stash := (m.setReg 51 (m.regs 1)).setReg 52 (m.regs 0)
  let base := ((stash.setReg 10 (m.regs 57)).setReg 11 (m.regs 61)).setReg 12 (.word 1)
  let slotInput := base.putWords 0 [pack s (ls ++ hs), s * ls.length, s, slot]
  let a := run junk loadPreparedSlotInsertion ω ⟨0, m, .running⟩ 10
  have ha : a = ⟨9, slotInput, .halted⟩ := by
    change run junk loadPreparedSlotInsertion ω ⟨0, m, .running⟩ 10 = _
    rw [loadPreparedSlotInsertion_correct]
    simp only [afterLoadPreparedSlotInsertion, slotInput, base, stash, Mem.putWords,
      hprep.slotWidth, hprep.slotIndex, hprep.splitOffset, hprep.oldSlots]
  have hKeyBase : SlottedKeyBlock base keyAddr (ls ++ hs) (lk ++ hk) := hkeys.copy rfl
  have hPtrBase : base.regs 10 = .ptr keyAddr := by
    simp [base, stash, Mem.setReg, Function.update, hprep.keyPtr]
  have hQueryBase : base.regs 11 = .word (W query) := by
    simp [base, stash, W, Mem.setReg, Function.update, hprep.key]
  have hRetBase : base.regs 12 ≠ .word 0 := by
    simpa only [base, Mem.setReg, Function.update_self] using hone
  let b := run junk insertSlottedKey ω ⟨0, a.mem, .running⟩ 13
  have hb : b.status = .halted ∧ b.mem.regs 0 = .word (W (pack s newSlots)) ∧
      SlottedKeyBlock b.mem keyAddr newSlots newKeys ∧ b.mem.space = m.space ∧
      b.mem.next = m.next ∧ b.mem.coin = m.coin ∧ ∀ j, j ≠ keyAddr → b.mem.heap j = m.heap j := by
    dsimp only [b]
    rw [ha]
    exact insertSlottedKey_correct junk ω base keyAddr block ls hs lk hk s slot query hKeyBase hblock
      hleft hspare hfree hquery hsw hfitS hls hhs hslot hPtrBase hQueryBase hRetBase
  obtain ⟨hbH, hbSlots, hbKeys, hbSpace, hbNext, hbCoin, hbHeap⟩ := hb
  have bKeep (j : ℕ) (hj : 13 ≤ j) : b.mem.regs j = a.mem.regs j :=
    run_preserves_high junk ω (show writesBelow insertSlottedKey 13 = true by decide) ⟨0, a.mem, .running⟩ 13 j hj
  have aKeep (j : ℕ) (hj : 13 ≤ j) (h51 : j ≠ 51) (h52 : j ≠ 52) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [slotInput, base, stash, Mem.putWords, Mem.setReg, Function.update, h51, h52,
      show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega,
      show j ≠ 10 by omega, show j ≠ 11 by omega, show j ≠ 12 by omega]
  have bRead (j : ℕ) (hj : 13 ≤ j) (h51 : j ≠ 51) (h52 : j ≠ 52) : b.mem.regs j = m.regs j :=
    (bKeep j hj).trans (aKeep j hj h51 h52)
  have bD : b.mem.regs 51 = .word (W D) := by
    rw [bKeep _ (by decide), ha]
    have hEq : slotInput.regs 51 = m.regs 1 := by
      simp [slotInput, base, stash, Mem.putWords, Mem.setReg, Function.update]
    exact hEq.trans hbranch
  have bC : b.mem.regs 52 = .word (W C) := by
    rw [bKeep _ (by decide), ha]
    have hEq : slotInput.regs 52 = m.regs 0 := by
      simp [slotInput, base, stash, Mem.putWords, Mem.setReg, Function.update]
    exact hEq.trans hcare
  let c := run junk finishInsertionStaging ω ⟨0, b.mem, .running⟩ 10
  have hc : c = ⟨9, afterInsertionStaging b.mem r n, .halted⟩ :=
    finishInsertionStaging_correct junk ω b.mem r n hrw (hn ▸ hfitR)
      ((bRead _ (by decide) (by decide) (by decide)).trans hprep.rowCount)
      ((bRead _ (by decide) (by decide) (by decide)).trans hprep.rowWidth)
      ((bRead _ (by decide) (by decide) (by decide)).trans hprep.rowRepeat)
  have cKeep (j : ℕ) (hj : 40 ≤ j) (h53 : j ≠ 53) (h54 : j ≠ 54) (h55 : j ≠ 55) (h58 : j ≠ 58) :
      c.mem.regs j = b.mem.regs j := by
    rw [hc]
    simp [afterInsertionStaging, Mem.setReg, Function.update, h53, h54, h55, h58,
      show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 8 by omega]
  have cRead (j : ℕ) (hj : 40 ≤ j) (h51 : j ≠ 51) (h52 : j ≠ 52)
      (h53 : j ≠ 53) (h54 : j ≠ 54) (h55 : j ≠ 55) (h58 : j ≠ 58) : c.mem.regs j = m.regs j :=
    (cKeep j hj h53 h54 h55 h58).trans (bRead j (by omega) h51 h52)
  have cStage : SlottedHeaderStaging c.mem L newKeys newSlots keyAddr r s := by
    constructor
    · intro i hi
      have hn : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [cRead _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hprep.first i hi
    · intro i hi
      have hn : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [cRead _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hprep.second i hi
    · intro i hi
      have hi5 : i < 5 := by simpa [fixedMatchWords] using hi
      interval_cases i
      · exact (cKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans bD
      · exact (cKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans bC
      · rw [hc]
        simp [afterInsertionStaging, fixedMatchWords, Mem.setReg, Function.update, hn]
      · rw [hc]
        simp [afterInsertionStaging, fixedMatchWords, Mem.setReg, Function.update, hn]
      · rw [hc]
        simpa [afterInsertionStaging, fixedMatchWords, Mem.setReg, Function.update] using
          (bRead _ (by decide) (by decide) (by decide)).trans hprep.rowWidth
    · exact (cRead _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hprep.mask
    · exact (cRead _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hprep.keyPtr
    · rw [hc]
      simpa [afterInsertionStaging, Mem.setReg, Function.update] using hbSlots
    · exact (cRead _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hprep.slotWidth
  have hcHeap : c.mem.heap = b.mem.heap := by rw [hc]; rfl
  have hcSpace : c.mem.space = b.mem.space := by rw [hc]; rfl
  have hcNext : c.mem.next = b.mem.next := by rw [hc]; rfl
  have hcCoin : c.mem.coin = b.mem.coin := by rw [hc]; rfl
  have hcHead : c.mem.heap addr = some head := by rw [hcHeap, hbHeap _ hsep.symm, hhead]
  have hcPtr : c.mem.regs 8 = .ptr addr := by
    rw [hc]
    simpa [afterInsertionStaging, Mem.setReg, Function.update] using
      (bRead _ (by decide) (by decide) (by decide)).trans hprep.headPtr
  have hcRet : c.mem.regs 32 ≠ .word 0 := by
    rw [hc]
    have hbr : b.mem.regs 32 ≠ .word 0 := by
      rw [bRead _ (by decide) (by decide) (by decide)]
      exact hret
    simpa [afterInsertionStaging, Mem.setReg, Function.update] using hbr
  let d := run junk commitSlottedHeader ω ⟨0, c.mem, .running⟩ 61
  obtain ⟨hdH, hdNext, hdCoin, hdSpace, hdRep⟩ := commitSlottedNode_correct junk ω c.mem
    L head newKeys newSlots addr keyAddr r s hword hhsize hcHead hown hsep
    (hbKeys.copy hcHeap) hcPtr hcRet cStage
  have haR : a.mem.regs 68 ≠ .word 0 := by rw [aKeep _ (by decide) (by decide) (by decide)]; exact hprep.ret
  have hbR : b.mem.regs 68 ≠ .word 0 := by rw [bKeep _ (by decide)]; exact haR
  have hcR : c.mem.regs 68 ≠ .word 0 := by rw [cKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbR
  have htrace : FragmentSequenceTrace junk ω 68 finishPreparedNodeInsertStages 94 m d.mem :=
    .consChecked (by decide) (by decide) hprep.ret (by change a.status = .halted; rw [ha])
      (.consChecked (by decide) (by decide) haR hbH
        (.consChecked (by decide) (by decide) hbR (by change c.status = .halted; rw [hc])
          (.consChecked (by decide) (by decide) hcR hdH (.nil _))))
  exact ⟨d.mem, htrace, hdNext.trans (hcNext.trans hbNext), hdCoin.trans (hcCoin.trans hbCoin),
    hdSpace.trans (hcSpace.trans hbSpace), hdRep⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionFields

open FusionTrie Classical

theorem pack_above_cutoff (r cutoff : ℕ) (xs : List ℕ) (hr : 0 < r) (hc : cutoff ≤ r)
    (hx : ∀ x ∈ xs, x < 2 ^ r) :
    let t := pack r xs
    t ^^^ (t &&& ((2 ^ cutoff - 1) * ones r xs.length)) =
      pack r (xs.map (keepAtOrAbove cutoff)) := by
  intro t
  let low := 2 ^ cutoff - 1
  have hlo : low < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) hc)
  have rep (n : ℕ) : pack r (List.replicate n low) = low * ones r n := by
    have he : List.replicate n low = (List.replicate n 1).map (low * ·) := by simp
    rw [he, ← pack_mul_map]
    rfl
  have meet (ys : List ℕ) :
      ys.zipWith (· &&& ·) (List.replicate ys.length low) = ys.map (keepBelow cutoff) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
        List.map_cons, ih, keepBelow]
      rfl
  rw [← rep, pack_and r hr _ _ (by simp) hx
    (fun v hv => ((List.mem_replicate.mp hv).2).symm ▸ hlo), meet]
  rw [pack_xor r hr _ _ (by simp) hx]
  · congr 1
    clear hx
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, keepAtOrAbove]
  · intro x hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact Nat.and_lt_two_pow _ hlo

set_option maxHeartbeats 2000000 in
theorem markPrefixRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} (first p : ℕ) (rows columns : List ℕ) (r col : ℕ)
    (hc : FusionTrie.Covers keys columns) (hf : first ∈ keys) (hk : ∀ k ∈ rows, k ∈ keys)
    (hwidth : columns.length < r) (hcol : col < r) (hrw : r ≤ w) (hfit : r * rows.length ≤ w)
    (hord : ∀ j i, columns[j]? = some i → (p < i ↔ col < j)) :
    let W := BitVec.ofNat w
    let q := FusionTrie.project columns first.testBit
    let b := rows.map (fun k => FusionTrie.project columns (FusionTrie.rowBranch keys k))
    let c := rows.map (fun k => FusionTrie.project columns (FusionTrie.rowCare keys k))
    let rep := ones r rows.length
    let g := guards r rows.length
    let start := m.putWords 0 [q, pack r b, pack r c, rep, g, col + 1, 0, r - 1 - col]
    let f := run junk markPrefixRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 0 = .word (W (pack r
        (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0)))) := by
  intro W q b c rep g start f
  let cutoff := col + 1
  let d := r - 1 - col
  let cf := c.map (keepAtOrAbove cutoff)
  let diff := ((q * rep) ^^^ pack r b) &&& pack r cf
  let mask := (((diff + g) - rep) ^^^ g) &&& g
  let marked := pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0))
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hrw
  have hcut : cutoff < 2 ^ w := (show cutoff ≤ w by dsimp [cutoff]; omega).trans_lt Nat.lt_two_pow_self
  have hd : d < 2 ^ w := (show d ≤ w by dsimp [d]; omega).trans_lt Nat.lt_two_pow_self
  have hcfit : ∀ x ∈ c, x < 2 ^ r := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact (FusionTrie.project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hwidth.le)
  have hwordMask : (1#w <<< (W cutoff).toNat) - 1#w =
      W (2 ^ cutoff - 1) := word_mask w cutoff hw hcut
  have hfilter :
      W (pack r c) ^^^ (W (pack r c) &&& (W (2 ^ cutoff - 1) * W rep)) = W (pack r cf) := by
    dsimp only [W]
    simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_and, ← BitVec.ofNat_xor]
    have hnat := pack_above_cutoff r cutoff c hr (by dsimp [cutoff]; omega) hcfit
    exact congrArg (BitVec.ofNat w) (by simpa [rep, cf, c] using hnat)
  have hgle : rep ≤ diff + g := (guard_ones r rows.length hr).trans (Nat.le_add_left _ _)
  have hgb : g < 2 ^ w := by
    have hb : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
    have hp := pack_bound r (List.replicate rows.length (2 ^ (r - 1)))
      (fun i hi => ((List.mem_replicate.mp hi).2).symm ▸ hb)
    exact (show g < 2 ^ (r * rows.length) by simpa [g, guards] using hp).trans_le
      (Nat.pow_le_pow_right (by decide) hfit)
  have hconv :
      (((((W q * W rep ^^^ W (pack r b)) &&& W (pack r cf)) + W g) - W rep) ^^^ W g) &&& W g =
        W mask := by
    have hb : rep < 2 ^ w := (guard_ones r rows.length hr).trans_lt hgb
    have hsub := BitVec.ofNat_sub_ofNat_of_le (w := w) (diff + g) rep hb hgle
    dsimp only [W, mask, diff] at hsub ⊢
    simp only [BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor, ← BitVec.ofNat_and,
      ← BitVec.ofNat_add, hsub]
  have hmaskfit : mask < 2 ^ w := Nat.and_lt_two_pow _ hgb
  have hshift : W mask >>> (W d).toNat = W marked := by
    rw [word_shr w mask d hmaskfit hd]
    dsimp only [marked, mask, diff, cf, c, cutoff, d, b, g, rep, q]
    have he := FusionTrie.prefix_update_mask rows columns r col hc hf hk hr hwidth hcol hord
    dsimp only at he
    simpa only [List.map_map, Function.comp_def] using congrArg (BitVec.ofNat w) he
  change _ ∧ _ ∧ _ ∧ _ ∧ f.mem.regs 0 = .word (W marked)
  dsimp only [W, cutoff, d] at hwordMask hfilter hconv hshift
  simp [f, run, Function.iterate_succ_apply', step, markPrefixRows, matchRowsBody, start,
    W, Mem.putWords, Mem.setReg, Function.update, BinOp.eval,
    -BitVec.toNat_ofNat, -BitVec.ofNat_xor, -BitVec.ofNat_pow]
  rw [hwordMask, hfilter, hconv, hshift]

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

private theorem applyPrefixMask_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (mask branch care : ℕ) (dir : Bool)
    (hmask : m.regs 0 = .word (BitVec.ofNat w mask))
    (hbranch : m.regs 1 = .word (BitVec.ofNat w branch))
    (hcare : m.regs 10 = .word (BitVec.ofNat w care))
    (hdir : m.regs 11 = .word (BitVec.ofNat w (if dir then 1 else 0))) :
    let W := BitVec.ofNat w
    let out := run junk applyPrefixMask ω ⟨0, m, .running⟩ 4
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 2 = .word (W (care ^^^ mask)) ∧
      out.mem.regs 1 = .word (W (branch ^^^ (if dir then mask else 0))) := by
  cases dir <;>
    simp [run, Function.iterate_succ_apply', step, applyPrefixMask, Mem.setReg, Function.update,
      BinOp.eval, hmask, hbranch, hcare, hdir, BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_xor]

attribute [local irreducible] run

/-- The old branch and care matrices are updated in parallel. The input
matrices already use the final column order, with a zero column if needed. -/
theorem patchExistingRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} {query first : ℕ} (ha : Matches keys query first) (hx : query ∉ keys)
    (rows columns : List ℕ) (r col : ℕ) (hc : Covers keys columns)
    (hk : ∀ k ∈ rows, k ∈ keys) (hwidth : columns.length < r) (hcol : col < r)
    (hrw : r ≤ w) (hfit : r * rows.length ≤ w)
    (hindex : ∀ i, columns[i]? = some (branchBit query first) ↔ i = col)
    (hsort : columns.Pairwise (· < ·)) :
    let W := BitVec.ofNat w
    let p := branchBit query first
    let q := project columns first.testBit
    let b := rows.map (fun k => project columns (rowBranch keys k))
    let c := rows.map (fun k => project columns (rowCare keys k))
    let saved := m.putWords 10 [pack r c, if first.testBit p then 1 else 0, 1]
    let start := saved.putWords 0 [q, pack r b, pack r c, ones r rows.length,
      guards r rows.length, col + 1, 0, r - 1 - col]
    let out := run junk patchExistingRows ω ⟨0, start, .running⟩ 20
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 2 = .word (W (pack r (rows.map (fun k => project columns (rowCare (insert query keys) k))))) ∧
      out.mem.regs 1 = .word (W (pack r (rows.map (fun k => project columns (rowBranch (insert query keys) k))))) := by
  intro W p q b c saved start out
  let mark := pack r (rows.map (fun k => if agreeAbove first k p then 2 ^ col else 0))
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hrw
  have horder j i (h : columns[j]? = some i) : p < i ↔ col < j :=
    above_pivot_iff_index hsort ((hindex col).mpr rfl) h
  let a := run junk markPrefixRows ω ⟨0, start, .running⟩ 15
  have specA : a.status = .halted ∧ a.mem.heap = saved.heap ∧ a.mem.next = saved.next ∧
      a.mem.coin = saved.coin ∧ a.mem.regs 0 = .word (W mark) :=
    markPrefixRows_correct junk ω saved first p rows columns r col hc ha.1 hk
      hwidth hcol hrw hfit horder
  obtain ⟨hhalt, hheap, hnext, hcoin, hmark⟩ := specA
  have hpreserve : ∀ i, 10 ≤ i → a.mem.regs i = start.regs i :=
    fun i hi => run_preserves_high junk ω (show writesBelow markPrefixRows 10 = true by decide)
      ⟨0, start, .running⟩ 15 i hi
  have privB : PrivateRegister markPrefixRows 1 := by
    intro ins hi
    simp [markPrefixRows, matchRowsBody] at hi
    rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst ins <;> decide
  have hb : a.mem.regs 1 = .word (W (pack r b)) := by
    rw [show a.mem.regs 1 = start.regs 1 from
      run_private_register junk ω privB ⟨0, start, .running⟩ 15]
    simp [start, W, Mem.putWords, Mem.setReg, Function.update]
  have hcare : a.mem.regs 10 = .word (W (pack r c)) := by
    rw [hpreserve 10 (by decide)]
    simp [start, saved, W, Mem.putWords, Mem.setReg, Function.update]
  have hdir : a.mem.regs 11 = .word (W (if first.testBit p then 1 else 0)) := by
    rw [hpreserve 11 (by decide)]
    simp [start, saved, W, Mem.putWords, Mem.setReg, Function.update]
  have hret : start.regs 12 ≠ .word 0 := by
    have hone : BitVec.ofNat w 1 ≠ 0 := by
      intro he
      have he' := congrArg BitVec.toNat he
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] at he'
    simpa [start, saved, W, Mem.putWords, Mem.setReg, Function.update] using hone
  let z := run junk applyPrefixMask ω ⟨0, a.mem, .running⟩ 4
  obtain ⟨hz, hzh, hzn, hzc, hcOut, hbOut⟩ :=
    applyPrefixMask_correct junk ω a.mem mark (pack r b) (pack r c) (first.testBit p)
      hmark hb hcare hdir
  obtain ⟨s₁, p₁⟩ := checkLinkedFragment_sound
    (show checkLinkedFragment markPrefixRows 12 = true by decide)
  obtain ⟨s₂, p₂⟩ := checkLinkedFragment_sound
    (show checkLinkedFragment applyPrefixMask 12 = true by decide)
  have trace : FragmentSequenceTrace junk ω 12 [markPrefixRows, applyPrefixMask] 19 start z.mem :=
    .cons (by decide) s₁ p₁ hret hhalt
      (.cons (by decide) s₂ p₂ (by rwa [hpreserve 12 (by decide)]) hz (.nil _))
  have hOut : out = ⟨(linkSequence 12 0 [markPrefixRows, applyPrefixMask]).length, z.mem, .halted⟩ :=
    trace.halt junk ω 12
  obtain ⟨hcPatch, hbPatch⟩ := patch_packed_old_rows ha hx rows columns r col hk hwidth.le hcol hindex
  rw [hOut]
  change _ ∧ _ ∧ _ ∧ _ ∧ z.mem.regs 2 = _ ∧ z.mem.regs 1 = _
  refine ⟨rfl, hzh.trans hheap, hzn.trans hnext, hzc.trans hcoin, ?_, ?_⟩
  · rw [hcOut, hcPatch]
  · rw [hbOut, hbPatch]

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

private theorem insert_digit_word {w : ℕ} (r : ℕ) (lo hi : List ℕ) (x : ℕ)
    (hfit : r * (lo ++ x :: hi).length ≤ w)
    (hl : ∀ y ∈ lo, y < 2 ^ r) (hh : ∀ y ∈ hi, y < 2 ^ r) :
    let W := BitVec.ofNat w
    let word := W (pack r (lo ++ hi))
    let split := (W (r * lo.length)).toNat
    let mask := W (2 ^ (r * lo.length) - 1)
    ((((word >>> split) <<< (W r).toNat) + W x) <<< split) + (word &&& mask) =
      W (pack r (lo ++ x :: hi)) := by
  intro W word split mask
  have hlen : r * (lo ++ x :: hi).length = r * (lo ++ hi).length + r := by
    simp [Nat.mul_add, Nat.add_comm, Nat.add_left_comm]
  have hshort : r * lo.length ≤ r * (lo ++ hi).length := Nat.mul_le_mul_left _ (by simp)
  have hwidth : r < 2 ^ w := (show r ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hsplit : r * lo.length < 2 ^ w := (show r * lo.length ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hword : pack r (lo ++ hi) < 2 ^ w :=
    (pack_bound r _ (fun y hy => (List.mem_append.mp hy).elim (hl y) (hh y))).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only [word, W, split, mask]
  rw [word_shr w _ _ hword hsplit, word_shl w _ _ hwidth, ← BitVec.ofNat_add,
    word_shl w _ _ hsplit, ← BitVec.ofNat_and, ← BitVec.ofNat_add, pack_insert r lo hi x hl]

set_option maxHeartbeats 1400000 in
theorem insertBothRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r : ℕ) (cl ch bl bh : List ℕ) (x y : ℕ) (hr : 0 < r) (hl : cl.length = bl.length)
    (hfitC : r * (cl ++ x :: ch).length ≤ w) (hfitB : r * (bl ++ y :: bh).length ≤ w)
    (hcl : ∀ a ∈ cl, a < 2 ^ r) (hch : ∀ a ∈ ch, a < 2 ^ r)
    (hbl : ∀ a ∈ bl, a < 2 ^ r) (hbh : ∀ a ∈ bh, a < 2 ^ r) :
    let W := BitVec.ofNat w
    let start := m.putWords 0 [pack r (cl ++ ch), pack r (bl ++ bh), r, r * cl.length, x, y]
    let out := run junk insertBothRows ω ⟨0, start, .running⟩ 16
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W (pack r (cl ++ x :: ch))) ∧
      out.mem.regs 1 = .word (W (pack r (bl ++ y :: bh))) := by
  intro W start out
  have hw : 0 < w := by
    have he : r * (cl ++ x :: ch).length = r * cl.length + r * ch.length + r := by
      simp [Nat.mul_add, Nat.add_comm, Nat.add_left_comm]
    omega
  have hs : r * cl.length < 2 ^ w :=
    ((Nat.mul_le_mul_left r (show cl.length ≤ (cl ++ x :: ch).length by simp)).trans
      hfitC).trans_lt Nat.lt_two_pow_self
  have hmask : (1#w <<< (W (r * cl.length)).toNat) - 1#w = W (2 ^ (r * cl.length) - 1) :=
    word_mask w _ hw hs
  have hc := insert_digit_word (w := w) r cl ch x hfitC hcl hch
  have hb := insert_digit_word (w := w) r bl bh y hfitB hbl hbh
  dsimp only at hc hb
  rw [← hl] at hb
  dsimp only [W] at hmask
  simp [out, start, W, run, Function.iterate_succ_apply', step, insertBothRows, Mem.putWords,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    -BitVec.shiftLeft_add_distrib]
  rw [hmask, hc, hb]
  exact ⟨rfl, rfl⟩

end DynStrings.Supplement.FusionFields


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem RowInsertionReady.copy {w : ℕ} {m n : Mem w} {a : RowInsertionArgs}
    (h : RowInsertionReady m a) (he : ∀ i, 13 ≤ i → n.regs i = m.regs i) :
    RowInsertionReady n a := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [he _ (by omega)]
    exact h.words j hj
  · rw [he _ (by decide)]
    exact h.ret

private theorem loadRowConstructor_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (a : RowInsertionArgs) (h : RowInsertionReady m a) :
    run junk loadRowConstructor ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 0 [a.care, a.branch, a.witnessOffset, a.width, a.column, a.newDirection], .halted⟩ := by
  have h0 := h.words 0 (by simp [RowInsertionArgs.words])
  have h1 := h.words 1 (by simp [RowInsertionArgs.words])
  have h2 := h.words 2 (by simp [RowInsertionArgs.words])
  have h3 := h.words 3 (by simp [RowInsertionArgs.words])
  have h4 := h.words 4 (by simp [RowInsertionArgs.words])
  have h5 := h.words 5 (by simp [RowInsertionArgs.words])
  simp [RowInsertionArgs.words] at h0 h1 h2 h3 h4 h5
  simp [run, Function.iterate_succ_apply', step, loadRowConstructor, Mem.putWords, Mem.setReg,
    Function.update, h0, h1, h2, h3, h4, h5]

private theorem loadOldRowPatch_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (a : RowInsertionArgs) (c b : ℕ) (h : RowInsertionReady m a)
    (hc : m.regs 0 = .word (BitVec.ofNat w c)) (hb : m.regs 1 = .word (BitVec.ofNat w b)) :
    let saved := (m.putWords 26 [c, b]).putWords 10 [a.care, a.witnessDirection, 1]
    let out := saved.putWords 0 [a.projectedWitness, a.branch, a.care, a.repeated,
      a.guard, a.cutoff, 0, a.markerShift]
    run junk loadOldRowPatch ω ⟨0, m, .running⟩ 14 = ⟨13, out, .halted⟩ := by
  have h0 := h.words 0 (by simp [RowInsertionArgs.words])
  have h1 := h.words 1 (by simp [RowInsertionArgs.words])
  have h6 := h.words 6 (by simp [RowInsertionArgs.words])
  have h7 := h.words 7 (by simp [RowInsertionArgs.words])
  have h8 := h.words 8 (by simp [RowInsertionArgs.words])
  have h9 := h.words 9 (by simp [RowInsertionArgs.words])
  have h10 := h.words 10 (by simp [RowInsertionArgs.words])
  have h11 := h.words 11 (by simp [RowInsertionArgs.words])
  simp [RowInsertionArgs.words] at h0 h1 h6 h7 h8 h9 h10 h11
  simp [run, Function.iterate_succ_apply', step, loadOldRowPatch, Mem.putWords, Mem.setReg,
    Function.update, h0, h1, h6, h7, h8, h9, h10, h11, hc, hb]

private theorem loadBothRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (care branch r offset x y : ℕ)
    (hc : m.regs 2 = .word (BitVec.ofNat w care)) (hb : m.regs 1 = .word (BitVec.ofNat w branch))
    (hr : m.regs 16 = .word (BitVec.ofNat w r)) (hoff : m.regs 25 = .word (BitVec.ofNat w offset))
    (hx : m.regs 26 = .word (BitVec.ofNat w x)) (hy : m.regs 27 = .word (BitVec.ofNat w y)) :
    run junk loadBothRows ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 0 [care, branch, r, offset, x, y], .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadBothRows, Mem.putWords, Mem.setReg,
    Function.update, hc, hb, hr, hoff, hx, hy]

private theorem traceCons {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragment code 32 = true) (hne : 0 < code.length)
    (hret : m.regs 32 ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω 32 rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω 32 (code :: rest) (t + T) m out := by
  obtain ⟨hc, hp⟩ := checkLinkedFragment_sound h
  exact .cons hne hc hp hret hs tail

attribute [local irreducible] run

set_option maxHeartbeats 2200000 in
/-- With the final column order present and a certified witness index,
construct the new row, patch all old rows, and insert the new row in both
matrices. The row order is the supplied split at the strict rank. -/
theorem insertFusionRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} {query first : ℕ} (ha : Matches keys query first) (hx : query ∉ keys)
    (lo hi columns : List ℕ) (r col i : ℕ) (hiw : i < (lo ++ hi).length)
    (hfirst : (lo ++ hi)[i] = first) (hc : Covers keys columns)
    (hk : ∀ k ∈ lo ++ hi, k ∈ keys) (hwidth : columns.length < r)
    (hp : columns[col]? = some (branchBit query first)) (hsort : columns.Pairwise (· < ·))
    (hfit : r * (lo ++ query :: hi).length ≤ w)
    (hready : RowInsertionReady m
      ⟨pack r ((lo ++ hi).map (fun k => project columns (rowCare keys k))),
       pack r ((lo ++ hi).map (fun k => project columns (rowBranch keys k))),
       r * i, r, col, (if query.testBit (branchBit query first) then 1 else 0),
       project columns first.testBit, ones r (lo ++ hi).length, guards r (lo ++ hi).length,
       col + 1, r - 1 - col, (if first.testBit (branchBit query first) then 1 else 0),
       r * lo.length⟩) :
    let W := BitVec.ofNat w
    let newKeys := insert query keys
    let newRows := lo ++ query :: hi
    let out := run junk insertFusionRows ω ⟨0, m, .running⟩ 83
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W (pack r (newRows.map (fun k => project columns (rowCare newKeys k))))) ∧
      out.mem.regs 1 = .word (W (pack r (newRows.map (fun k => project columns (rowBranch newKeys k))))) := by
  intro W newKeys newRows out
  let rows := lo ++ hi
  let c := fun k => project columns (rowCare newKeys k)
  let b := fun k => project columns (rowBranch newKeys k)
  let a : RowInsertionArgs :=
    ⟨pack r (rows.map (fun k => project columns (rowCare keys k))),
      pack r (rows.map (fun k => project columns (rowBranch keys k))),
      r * i, r, col, if query.testBit (branchBit query first) then 1 else 0,
      project columns first.testBit, ones r rows.length, guards r rows.length, col + 1, r - 1 - col,
      if first.testBit (branchBit query first) then 1 else 0, r * lo.length⟩
  have hcol : col < r := (List.getElem?_eq_some_iff.mp hp).1.trans hwidth
  have hindex := unique_pivot_index hsort hp
  have hr : 0 < r := by omega
  have hlen : r * newRows.length = r * rows.length + r := by
    simp [rows, newRows, Nat.mul_add, Nat.add_comm, Nat.add_left_comm]
  have hrw : r ≤ w := by change r * newRows.length ≤ w at hfit; omega
  have hprev : r * rows.length ≤ w := by change r * newRows.length ≤ w at hfit; omega
  let s₀ := run junk loadRowConstructor ω ⟨0, m, .running⟩ 7
  have h₀ : s₀ = ⟨6, m.putWords 0 [a.care, a.branch, r * i, r, col, a.newDirection], .halted⟩ :=
    loadRowConstructor_correct junk ω m a hready
  have r₀ : RowInsertionReady s₀.mem a := (show RowInsertionReady m a from hready).copy
    (fun j hj => run_preserves_high junk ω (show writesBelow loadRowConstructor 13 = true by decide)
      ⟨0, m, .running⟩ 7 j hj)
  let s₁ := run junk constructInsertedRow ω ⟨0, s₀.mem, .running⟩ 18
  have spec₁ : s₁.status = .halted ∧ s₁.mem.heap = m.heap ∧ s₁.mem.next = m.next ∧ s₁.mem.coin = m.coin ∧
      s₁.mem.regs 0 = .word (W (c query)) ∧ s₁.mem.regs 1 = .word (W (b query)) := by
    dsimp only [s₁]
    rw [h₀]
    exact constructInsertedRow_correct junk ω m ha hx rows columns r col i hiw hfirst hp hsort hwidth hrw hprev
  have r₁ : RowInsertionReady s₁.mem a := r₀.copy
    (fun j hj => run_preserves_high junk ω (show writesBelow constructInsertedRow 13 = true by decide)
      ⟨0, s₀.mem, .running⟩ 18 j hj)
  obtain ⟨h₁, hp₁, hn₁, hk₁, hc₁, hb₁⟩ := spec₁
  let saved := s₁.mem.putWords 26 [c query, b query]
  let patchStart := (saved.putWords 10 [a.care, a.witnessDirection, 1]).putWords 0
    [a.projectedWitness, a.branch, a.care, a.repeated, a.guard, a.cutoff, 0, a.markerShift]
  let s₂ := run junk loadOldRowPatch ω ⟨0, s₁.mem, .running⟩ 14
  have h₂ : s₂ = ⟨13, patchStart, .halted⟩ := loadOldRowPatch_correct junk ω s₁.mem a _ _ r₁ hc₁ hb₁
  let s₃ := run junk patchExistingRows ω ⟨0, s₂.mem, .running⟩ 20
  have spec₃ : s₃.status = .halted ∧ s₃.mem.heap = saved.heap ∧ s₃.mem.next = saved.next ∧
      s₃.mem.coin = saved.coin ∧ s₃.mem.regs 2 = .word (W (pack r (rows.map c))) ∧
      s₃.mem.regs 1 = .word (W (pack r (rows.map b))) := by
    dsimp only [s₃]
    rw [h₂]
    exact patchExistingRows_correct junk ω saved ha hx rows columns r col hc hk hwidth hcol hrw hprev hindex hsort
  obtain ⟨h₃, hp₃, hn₃, hk₃, hc₃, hb₃⟩ := spec₃
  have preserve₃ : ∀ j, 13 ≤ j → s₃.mem.regs j = s₂.mem.regs j :=
    fun j hj => run_preserves_high junk ω (show writesBelow patchExistingRows 13 = true by decide)
      ⟨0, s₂.mem, .running⟩ 20 j hj
  have hw₁ := r₁.words 3 (by simp [RowInsertionArgs.words])
  have hs₁ := r₁.words 12 (by simp [RowInsertionArgs.words])
  simp [RowInsertionArgs.words, a] at hw₁ hs₁
  have hw₃ : s₃.mem.regs 16 = .word (W r) := by
    rw [preserve₃ _ (by decide), h₂]
    simpa [patchStart, saved, W, Mem.putWords, Mem.setReg, Function.update] using hw₁
  have hi₃ : s₃.mem.regs 25 = .word (W (r * lo.length)) := by
    rw [preserve₃ _ (by decide), h₂]
    simpa [patchStart, saved, W, Mem.putWords, Mem.setReg, Function.update] using hs₁
  have x₃ : s₃.mem.regs 26 = .word (W (c query)) := by
    rw [preserve₃ _ (by decide), h₂]
    simp [patchStart, saved, W, Mem.putWords, Mem.setReg, Function.update]
  have y₃ : s₃.mem.regs 27 = .word (W (b query)) := by
    rw [preserve₃ _ (by decide), h₂]
    simp [patchStart, saved, W, Mem.putWords, Mem.setReg, Function.update]
  let s₄ := run junk loadBothRows ω ⟨0, s₃.mem, .running⟩ 7
  have h₄ : s₄ = ⟨6, s₃.mem.putWords 0
      [pack r (rows.map c), pack r (rows.map b), r, r * lo.length, c query, b query], .halted⟩ :=
    loadBothRows_correct junk ω s₃.mem _ _ _ _ _ _ hc₃ hb₃ hw₃ hi₃ x₃ y₃
  let s₅ := run junk insertBothRows ω ⟨0, s₄.mem, .running⟩ 16
  have hfC (ks : List ℕ) : ∀ x ∈ ks.map c, x < 2 ^ r := by
    intro x h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    exact (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hwidth.le)
  have hfB (ks : List ℕ) : ∀ x ∈ ks.map b, x < 2 ^ r := by
    intro x h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    exact (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) hwidth.le)
  have spec₅ : s₅.status = .halted ∧ s₅.mem.heap = s₃.mem.heap ∧ s₅.mem.next = s₃.mem.next ∧
      s₅.mem.coin = s₃.mem.coin ∧ s₅.mem.regs 0 = .word (W (pack r (newRows.map c))) ∧
      s₅.mem.regs 1 = .word (W (pack r (newRows.map b))) := by
    have hC : r * (lo.map c ++ c query :: hi.map c).length ≤ w := by simpa [newRows] using hfit
    have hB : r * (lo.map b ++ b query :: hi.map b).length ≤ w := by simpa [newRows] using hfit
    dsimp only [s₅]
    rw [h₄]
    simpa only [rows, newRows, List.map_append, List.map_cons, List.length_map] using
      insertBothRows_correct junk ω s₃.mem r (lo.map c) (hi.map c) (lo.map b) (hi.map b)
        (c query) (b query) hr (by simp) hC hB (hfC lo) (hfC hi) (hfB lo) (hfB hi)
  obtain ⟨h₅, hp₅, hn₅, hk₅, hc₅, hb₅⟩ := spec₅
  have r₂ : s₂.mem.regs 32 ≠ .word 0 := by
    rw [h₂]
    simpa [patchStart, saved, Mem.putWords, Mem.setReg, Function.update] using r₁.ret
  have r₃ : s₃.mem.regs 32 ≠ .word 0 := by rw [preserve₃ _ (by decide)]; exact r₂
  have r₄ : s₄.mem.regs 32 ≠ .word 0 := by
    rw [h₄]
    simpa [Mem.putWords, Mem.setReg, Function.update] using r₃
  have trace : FragmentSequenceTrace junk ω 32 rowInsertionStages 82 m s₅.mem :=
    traceCons (by decide) (by decide) hready.ret (by change s₀.status = .halted; rw [h₀])
      (traceCons (by decide) (by decide) r₀.ret h₁
        (traceCons (by decide) (by decide) r₁.ret (by change s₂.status = .halted; rw [h₂])
          (traceCons (by decide) (by decide) r₂ h₃
            (traceCons (by decide) (by decide) r₃ (by change s₄.status = .halted; rw [h₄])
              (traceCons (by decide) (by decide) r₄ h₅ (.nil _))))))
  have hout : out = ⟨(linkSequence 32 0 rowInsertionStages).length, s₅.mem, .halted⟩ :=
    trace.halt junk ω 32
  rw [hout]
  refine ⟨rfl, hp₅.trans (hp₃.trans ?_), hn₅.trans (hn₃.trans ?_), hk₅.trans (hk₃.trans ?_), hc₅, hb₅⟩
  · simpa [saved] using hp₁
  · simpa [saved] using hn₁
  · simpa [saved] using hk₁

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem cover_after_insert_column {keys : Finset ℕ} {lo hi : List ℕ} (p : ℕ)
    (h : Covers keys (lo ++ hi)) : Covers keys (lo ++ p :: hi) := by
  intro k hk i hiCare
  have hp := h k hk i hiCare
  simp only [List.mem_append, List.mem_cons] at hp ⊢
  exact hp.elim Or.inl (Or.inr ∘ Or.inr)

set_option maxHeartbeats 1500000 in
theorem openFusionColumns_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys : Finset ℕ) (rows lo hi : List ℕ) (p r : ℕ)
    (hk : ∀ key ∈ rows, key ∈ keys) (hc : Covers keys (lo ++ hi)) (hp : p ∉ lo ++ hi)
    (hwidth : (lo ++ p :: hi).length < r) (hrw : r ≤ w) :
    let W := BitVec.ofNat w
    let bc := fun columns => rows.map (fun key => project columns (rowBranch keys key))
    let cc := fun columns => rows.map (fun key => project columns (rowCare keys key))
    let start := m.putWords 0 [pack r (cc (lo ++ hi)), pack r (bc (lo ++ hi)), lo.length, ones r rows.length]
    let out := run junk openFusionColumns ω ⟨0, start, .running⟩ 13
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W (pack r (cc (lo ++ p :: hi)))) ∧
      out.mem.regs 1 = .word (W (pack r (bc (lo ++ p :: hi)))) := by
  intro W bc cc start out
  let col := lo.length
  let src := lo ++ hi
  let tgt := lo ++ p :: hi
  let n := rows.length
  let low := (2 ^ col - 1) * ones r n
  have hlen : col ≤ src.length ∧ src.length + 1 = tgt.length := by simp [col, src, tgt, Nat.add_assoc]
  change tgt.length < r at hwidth
  have hcol : col < r := by omega
  have hr : 0 < r := by omega
  have hw : 0 < w := hr.trans_le hrw
  have hcword : col < 2 ^ w := (hcol.trans_le hrw).trans Nat.lt_two_pow_self
  have hOne := Nat.one_lt_two_pow hw.ne'
  have hmk : (1#w <<< (W col).toNat) - 1#w = W (2 ^ col - 1) :=
    word_mask w col hw hcword
  have hmul : W (2 ^ col - 1) * W (ones r n) = W low := BitVec.ofNat_mul_ofNat _ _
  have patch (f : ℕ → ℕ → Bool) (hs : ∀ k ∈ rows, f k p = false) :
      let xs := rows.map (fun k => project src (f k))
      let old := W (pack r xs)
      let bot := old &&& W low
      bot ^^^ ((old ^^^ bot) <<< (1#w).toNat) =
        W (pack r (rows.map (fun k => project tgt (f k)))) := by
    intro xs old bot
    have hB (x : ℕ) (hx : x ∈ xs) : x < 2 ^ (r - 1) := by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact (project_bound _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hpure := pack_insertZeroBit r col xs hr hcol hB
    have hlen' : xs.length = n := by simp [xs, n]
    have hstep (x : ℕ) : W x <<< (1#w).toNat = W (x <<< 1) := word_shl w x 1 hOne
    have hmap :
        xs.map (insertZeroBit col) = rows.map (fun k => project tgt (f k)) := by
      simp only [xs, List.map_map]
      apply List.map_congr_left
      intro k hm
      exact project_insert_zero lo hi p (f k) (hs k hm)
    dsimp only [W, old, bot]
    rw [← BitVec.ofNat_and, ← BitVec.ofNat_xor, hstep, ← BitVec.ofNat_xor]
    dsimp only at hpure
    rw [hlen'] at hpure
    rw [show low = (2 ^ col - 1) * ones r n from rfl, hpure, hmap]
  have h0 (k : ℕ) (hrow : k ∈ rows) : rowCare keys k p = false :=
    @decide_eq_false (Cares keys k p) (Classical.propDecidable _)
      (fun h => hp (hc k (hk k hrow) p h))
  have hxC := patch (rowCare keys) h0
  have hxB := patch (rowBranch keys) (fun k hm => by simp [rowBranch, h0 k hm])
  dsimp only at hxC hxB
  dsimp only [W, col, n] at hmk hmul hxC hxB
  simp [out, start, W, run, Function.iterate_succ_apply', step, openFusionColumns,
    Mem.putWords, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    -BitVec.ofNat_xor]
  rw [hmk, hmul, hxC, hxB]
  exact ⟨rfl, rfl⟩

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionTrie

open FusionFields

private theorem loadOpeningColumns_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (a : RowInsertionArgs) (h : RowInsertionReady m a) :
    run junk loadOpeningColumns ω ⟨0, m, .running⟩ 5 =
      ⟨4, m.putWords 0 [a.care, a.branch, a.column, a.repeated], .halted⟩ := by
  have h0 := h.words 0 (by simp [RowInsertionArgs.words])
  have h1 := h.words 1 (by simp [RowInsertionArgs.words])
  have h4 := h.words 4 (by simp [RowInsertionArgs.words])
  have h7 := h.words 7 (by simp [RowInsertionArgs.words])
  simp [RowInsertionArgs.words] at h0 h1 h4 h7
  simp [run, Function.iterate_succ_apply', step, loadOpeningColumns, Mem.putWords, Mem.setReg,
    Function.update, h0, h1, h4, h7]

private theorem saveOpenedColumns_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (c b : ℕ) (hc : m.regs 0 = .word (BitVec.ofNat w c))
    (hb : m.regs 1 = .word (BitVec.ofNat w b)) :
    run junk saveOpenedColumns ω ⟨0, m, .running⟩ 3 = ⟨2, m.putWords 13 [c, b], .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveOpenedColumns, Mem.putWords, Mem.setReg,
    Function.update, hc, hb]

private theorem openedColumnsReady {w : ℕ} (m : Mem w) (a : RowInsertionArgs) (c b : ℕ)
    (h : RowInsertionReady m a) :
    RowInsertionReady (m.putWords 13 [c, b]) { a with care := c, branch := b } := by
  constructor
  · intro j hj
    rcases j with _ | _ | j
    · simp [RowInsertionArgs.words, Mem.putWords, Mem.setReg, Function.update]
    · simp [RowInsertionArgs.words, Mem.putWords, Mem.setReg, Function.update]
    · have ht : j + 2 < a.words.length := by simpa [RowInsertionArgs.words] using hj
      have h0 : 13 + (j + 2) ≠ 13 := by omega
      have h1 : 13 + (j + 2) ≠ 14 := by omega
      simpa [RowInsertionArgs.words, Mem.putWords, Mem.setReg, Function.update, h0, h1] using
        (show m.regs (13 + (j + 2)) = _ from h.words (j + 2) ht)
  · simpa [Mem.putWords, Mem.setReg, Function.update] using h.ret

private theorem openingTraceCons {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragment code 33 = true) (hne : 0 < code.length)
    (hret : m.regs 33 ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω 33 rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω 33 (code :: rest) (t + T) m out := by
  obtain ⟨hc, hp⟩ := checkLinkedFragment_sound h
  exact .cons hne hc hp hret hs tail

attribute [local irreducible] run

set_option maxHeartbeats 1800000 in
/-- Insert a new significant column and its key in both matrices.
The program starts with the old column order and writes the exact matrices
of the updated key set in the new column and row orders. -/
theorem insertFusionRowsNewColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    {keys : Finset ℕ} {query first : ℕ} (ha : Matches keys query first) (hx : query ∉ keys)
    (lo hi earlier later : List ℕ) (r i : ℕ)
    (hiw : i < (lo ++ hi).length) (hfirst : (lo ++ hi)[i] = first)
    (hc : Covers keys (earlier ++ later)) (hk : ∀ k ∈ lo ++ hi, k ∈ keys)
    (hp : branchBit query first ∉ earlier ++ later)
    (hsort : (earlier ++ branchBit query first :: later).Pairwise (· < ·))
    (hwidth : (earlier ++ branchBit query first :: later).length < r)
    (hfit : r * (lo ++ query :: hi).length ≤ w)
    (hready : RowInsertionReady m (makeRowInsertionArgs keys (lo ++ hi) (earlier ++ later)
      (earlier ++ branchBit query first :: later) query first r earlier.length i (r * lo.length)))
    (hret : m.regs 33 ≠ .word 0) :
    let W := BitVec.ofNat w
    let cols := earlier ++ branchBit query first :: later
    let out := run junk insertFusionRowsNewColumn ω ⟨0, m, .running⟩ 105
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W (pack r ((lo ++ query :: hi).map
        (fun k => project cols (rowCare (insert query keys) k))))) ∧
      out.mem.regs 1 = .word (W (pack r ((lo ++ query :: hi).map
        (fun k => project cols (rowBranch (insert query keys) k))))) := by
  intro W cols out
  let p := branchBit query first
  let rows := lo ++ hi
  let a := makeRowInsertionArgs keys rows (earlier ++ later) cols query first r earlier.length i (r * lo.length)
  let c := pack r (rows.map (fun k => project cols (rowCare keys k)))
  let b := pack r (rows.map (fun k => project cols (rowBranch keys k)))
  have hC : cols[earlier.length]? = some p := by simp [cols, p, List.getElem?_append_right]
  have hrw : r ≤ w := by
    exact (show r ≤ r * (lo ++ query :: hi).length by
      simpa using Nat.mul_le_mul_left r (show 1 ≤ (lo ++ query :: hi).length by simp; omega)).trans hfit
  let x := run junk loadOpeningColumns ω ⟨0, m, .running⟩ 5
  have hxEq : x = ⟨4, m.putWords 0 [a.care, a.branch, a.column, a.repeated], .halted⟩ :=
    loadOpeningColumns_correct junk ω m a hready
  have hxCopy : ∀ j, 13 ≤ j → x.mem.regs j = m.regs j :=
    fun j hj => run_preserves_high junk ω (show writesBelow loadOpeningColumns 13 = true by decide)
      ⟨0, m, .running⟩ 5 j hj
  let y := run junk openFusionColumns ω ⟨0, x.mem, .running⟩ 13
  have hy : y.status = .halted ∧ y.mem.heap = m.heap ∧ y.mem.next = m.next ∧ y.mem.coin = m.coin ∧
      y.mem.regs 0 = .word (W c) ∧ y.mem.regs 1 = .word (W b) := by
    dsimp only [y]
    rw [hxEq]
    exact openFusionColumns_correct junk ω m keys rows earlier later p r hk hc hp hwidth hrw
  obtain ⟨hyH, hyM, hyN, hyC, hy0, hy1⟩ := hy
  have hyCopy : ∀ j, 13 ≤ j → y.mem.regs j = x.mem.regs j :=
    fun j hj => run_preserves_high junk ω (show writesBelow openFusionColumns 13 = true by decide)
      ⟨0, x.mem, .running⟩ 13 j hj
  have hyReady : RowInsertionReady y.mem a := (hready.copy hxCopy).copy hyCopy
  let z := run junk saveOpenedColumns ω ⟨0, y.mem, .running⟩ 3
  have hz : z = ⟨2, y.mem.putWords 13 [c, b], .halted⟩ := saveOpenedColumns_correct junk ω y.mem c b hy0 hy1
  have hzW : RowInsertionReady z.mem
      (makeRowInsertionArgs keys rows cols cols query first r earlier.length i (r * lo.length)) := by
    rw [hz]
    exact openedColumnsReady y.mem a c b hyReady
  let d := run junk insertFusionRows ω ⟨0, z.mem, .running⟩ 83
  have hd : d.status = .halted ∧ d.mem.heap = z.mem.heap ∧ d.mem.next = z.mem.next ∧ d.mem.coin = z.mem.coin ∧
      d.mem.regs 0 = .word (W (pack r ((lo ++ query :: hi).map
        (fun k => project cols (rowCare (insert query keys) k))))) ∧
      d.mem.regs 1 = .word (W (pack r ((lo ++ query :: hi).map
        (fun k => project cols (rowBranch (insert query keys) k))))) :=
    insertFusionRows_correct junk ω z.mem ha hx lo hi cols r earlier.length i hiw hfirst
      (cover_after_insert_column p hc) hk hwidth hC hsort hfit hzW
  obtain ⟨hdH, hdM, hdN, hdC, hd0, hd1⟩ := hd
  have hxR : x.mem.regs 33 ≠ .word 0 := by rw [hxCopy _ (by decide)]; exact hret
  have hyR : y.mem.regs 33 ≠ .word 0 := by rw [hyCopy _ (by decide)]; exact hxR
  have hzR : z.mem.regs 33 ≠ .word 0 := by
    rw [hz]
    simpa [Mem.putWords, Mem.setReg, Function.update] using hyR
  have trace : FragmentSequenceTrace junk ω 33 openAndInsertStages 104 m d.mem :=
    openingTraceCons (by decide) (by decide) hret (by change x.status = .halted; rw [hxEq])
      (openingTraceCons (by decide) (by decide) hxR hyH
        (openingTraceCons (by decide) (by decide) hyR (by change z.status = .halted; rw [hz])
          (openingTraceCons (by decide) (by decide) hzR hdH (.nil _))))
  have hOut : out = ⟨(linkSequence 33 0 openAndInsertStages).length, d.mem, .halted⟩ :=
    trace.halt junk ω 33
  rw [hOut]
  refine ⟨rfl, hdM.trans ?_, hdN.trans ?_, hdC.trans ?_, hd0, hd1⟩
  · rw [hz]
    simpa using hyM
  · rw [hz]
    simpa using hyN
  · rw [hz]
    simpa using hyC

end DynStrings.Supplement.FusionTrie


namespace DynStrings.Supplement.FusionFields

open FusionTrie

def insertPreparedNodeExistingColumn : Program := runPreparedNodeInsert insertFusionRows

attribute [local irreducible] run

set_option maxHeartbeats 1600000 in
theorem runPreparedNodeInsert_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (updateRows : Program) (t : ℕ)
    (lk hk ls hs : List ℕ) (addr keyAddr query slot r s : ℕ)
    (h : PreparedNodeInsert m L lk hk ls hs addr keyAddr query slot r s)
    (hclosed : checkLinkedFragment updateRows 68 = true) (hne : 0 < updateRows.length)
    (hLow : writesBelow updateRows 32 = true)
    (hrow : let out := run junk updateRows ω ⟨0, m, .running⟩ t
      out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
        out.mem.regs 0 = .word (BitVec.ofNat w (pack r ((lk ++ query :: hk).map fun key =>
          project L.positions (rowCare (lk ++ query :: hk).toFinset key)))) ∧
        out.mem.regs 1 = .word (BitVec.ofNat w (pack r ((lk ++ query :: hk).map fun key =>
          project L.positions (rowBranch (lk ++ query :: hk).toFinset key))))) :
    let out := run junk (runPreparedNodeInsert updateRows) ω ⟨0, m, .running⟩ (t + 95)
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      ∃ head, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head := by
  intro out
  let a := run junk updateRows ω ⟨0, m, .running⟩ t
  obtain ⟨hHalt, hHeap, hNext, hCoin, hCare, hBranch⟩ := hrow
  have aKeep (j : ℕ) (hj : 32 ≤ j) : a.mem.regs j = m.regs j :=
    run_preserves_high junk ω hLow ⟨0, m, .running⟩ t j hj
  have aReady := h.stage.copy (fun i hi => aKeep i (by omega))
  have aRet : a.mem.regs 32 ≠ .word 0 := by rw [aKeep _ le_rfl]; exact h.innerReturn
  obtain ⟨head, hh, hsize, hown⟩ := h.header
  obtain ⟨block, hblock, hfree⟩ := h.keySlot
  obtain ⟨b, btrace, bNext, bCoin, bSpace, bNode⟩ :=
    finishPreparedNodeInsert_trace junk ω a.mem L head block lk hk ls hs addr keyAddr query slot r s
      h.wordSize ((congrFun hHeap addr).trans hh) hsize hown h.separate ((congrFun hHeap keyAddr).trans hblock) (h.keyBlock.copy hHeap)
      h.aligned hfree h.unused h.keyFit h.slotWidth h.rowWidth h.allSlotsFit h.allRowsFit
      h.leftSlotsFit h.rightSlotsFit h.slotFit aReady aRet hCare hBranch
  have trace : FragmentSequenceTrace junk ω 68 (updateRows :: finishPreparedNodeInsertStages) (t + 94) m b :=
    .consChecked hclosed hne h.stage.ret hHalt btrace
  have hOut : out = ⟨(linkSequence 68 0 (updateRows :: finishPreparedNodeInsertStages)).length, b, .halted⟩ := by
    simpa only [out, runPreparedNodeInsert, Nat.add_assoc] using trace.halt junk ω 68
  have hSpace : a.mem.space = m.space := by unfold Mem.space; rw [hNext, hHeap]
  rw [hOut]
  exact ⟨rfl, bNext.trans hNext, bCoin.trans hCoin, bSpace.trans hSpace, bNode⟩

private theorem insert_row_key_set (lo hi : List ℕ) (x : ℕ) :
    (lo ++ x :: hi).toFinset = insert x (lo ++ hi).toFinset := by
  ext y
  simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_cons]
  tauto

set_option maxRecDepth 4096 in
theorem insertPreparedNodeExistingColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (lk hk ls hs : List ℕ) (addr keyAddr query slot r s first col i : ℕ)
    (h : PreparedNodeInsert m L lk hk ls hs addr keyAddr query slot r s)
    (hmatch : Matches (lk ++ hk).toFinset query first) (hquery : query ∉ (lk ++ hk).toFinset)
    (hi : i < (lk ++ hk).length) (hfirst : (lk ++ hk)[i] = first)
    (hcover : Covers (lk ++ hk).toFinset L.positions)
    (hpivot : L.positions[col]? = some (branchBit query first)) (hsort : L.positions.Pairwise (· < ·))
    (hwidth : L.positions.length < r)
    (hrow : RowInsertionReady m (makeRowInsertionArgs (lk ++ hk).toFinset (lk ++ hk) L.positions
      L.positions query first r col i (r * lk.length))) :
    let out := run junk insertPreparedNodeExistingColumn ω ⟨0, m, .running⟩ 178
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      ∃ head, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head := by
  apply runPreparedNodeInsert_correct junk ω m L insertFusionRows 83 lk hk ls hs addr keyAddr query slot r s h
    (by decide) (by decide) (by decide)
  rw [insert_row_key_set]
  exact insertFusionRows_correct junk ω m hmatch hquery lk hk L.positions r col i hi hfirst hcover
    (fun k hk => List.mem_toFinset.mpr hk) hwidth hpivot hsort h.allRowsFit hrow

set_option maxRecDepth 4096 in
theorem insertPreparedNodeNewColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (lk hk ls hs earlier later : List ℕ)
    (addr keyAddr query slot r s first i : ℕ)
    (h : PreparedNodeInsert m L lk hk ls hs addr keyAddr query slot r s)
    (hmatch : Matches (lk ++ hk).toFinset query first) (hquery : query ∉ (lk ++ hk).toFinset)
    (hi : i < (lk ++ hk).length) (hfirst : (lk ++ hk)[i] = first)
    (hcover : Covers (lk ++ hk).toFinset (earlier ++ later))
    (hcolumns : L.positions = earlier ++ branchBit query first :: later)
    (hpivot : branchBit query first ∉ earlier ++ later)
    (hsort : L.positions.Pairwise (· < ·)) (hwidth : L.positions.length < r)
    (hrow : RowInsertionReady m (makeRowInsertionArgs (lk ++ hk).toFinset (lk ++ hk)
      (earlier ++ later) L.positions query first r earlier.length i (r * lk.length)))
    (hr : m.regs 33 ≠ .word 0) :
    let out := run junk insertPreparedNodeNewColumn ω ⟨0, m, .running⟩ 200
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      ∃ head, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head := by
  apply runPreparedNodeInsert_correct junk ω m L insertFusionRowsNewColumn 105 lk hk ls hs addr keyAddr query slot r s h
    (by decide) (by decide) (by decide)
  rw [insert_row_key_set, hcolumns]
  rw [hcolumns] at hrow hsort hwidth
  exact insertFusionRowsNewColumn_correct junk ω m hmatch hquery lk hk earlier later r i hi hfirst hcover
    (fun k hk => List.mem_toFinset.mpr hk) hpivot hsort hwidth h.allRowsFit hrow hr

end DynStrings.Supplement.FusionFields

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (lk hk ls hs earlier later : List ℕ)
    (addr keyAddr query slot r s first i : ℕ)
    (h : PreparedNodeInsert m L lk hk ls hs addr keyAddr query slot r s)
    (hmatch : Matches (lk ++ hk).toFinset query first) (hquery : query ∉ (lk ++ hk).toFinset)
    (hi : i < (lk ++ hk).length) (hfirst : (lk ++ hk)[i] = first)
    (hcover : Covers (lk ++ hk).toFinset (earlier ++ later))
    (hcolumns : L.positions = earlier ++ branchBit query first :: later)
    (hpivot : branchBit query first ∉ earlier ++ later)
    (hsort : L.positions.Pairwise (· < ·)) (hwidth : L.positions.length < r)
    (hrow : RowInsertionReady m (makeRowInsertionArgs (lk ++ hk).toFinset (lk ++ hk)
      (earlier ++ later) L.positions query first r earlier.length i (r * lk.length)))
    (hr : m.regs 33 ≠ .word 0) :
    let out := run junk insertPreparedNodeNewColumn ω ⟨0, m, .running⟩ 200
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      ∃ head, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head :=
  insertPreparedNodeNewColumn_correct junk ω m L lk hk ls hs earlier later addr keyAddr query slot r s first i h hmatch hquery hi hfirst hcover hcolumns hpivot hsort hwidth hrow hr
