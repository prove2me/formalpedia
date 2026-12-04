-- Prove2me | solution 1 for DynStrings.Supplement.fusion_writable_leaf_insert_with_room
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T14:50:31.654518+00:00
-- url     : https://prove2.me/submissions/4d9e1f7f-a838-43bb-95bb-821716918ee5

import Definitions.hex_51.hex_2f.Def_DynStrings_Supplement_FusionOwnedInsertion
import Theorems.hex_d8.hex_1e.Thm_DynStrings_Supplement_fusion_projection_repair

set_option Elab.async false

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

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem pack_range (r n : ℕ) (f : ℕ → ℕ) :
    pack r ((List.range n).map f) = ∑ i ∈ Finset.range n, 2 ^ (r * i) * f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.range_succ, List.map_append, pack_append, Finset.sum_range_succ, ih]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, pack,
      Nat.mul_zero, Nat.zero_add]
    exact Nat.add_comm _ _

/-- The coefficient on the diagonal indexed by t in the product of two
radix expansions. -/
def blockCoeff (a b : ℕ) (f g : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ ij ∈ (Finset.range a ×ˢ Finset.range b).filter (fun ij => ij.1 + ij.2 = t),
    f ij.1 * g ij.2

/-- Equal-parity blocks are spaced by two blocks, so long products can
be grouped according to their convolution diagonals. -/
theorem pack_block_product (r a b : ℕ) (f g : ℕ → ℕ) :
    pack r ((List.range a).map f) * pack r ((List.range b).map g) =
      pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
  let s := Finset.range a ×ˢ Finset.range b
  have hmaps : ∀ ij ∈ s, ij.1 + ij.2 ∈ Finset.range (a + b) := by
    intro ij hij
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hij
    exact Finset.mem_range.mpr (Nat.add_lt_add (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))
  let terms := fun ij : ℕ × ℕ => 2 ^ (r * (ij.1 + ij.2)) * (f ij.1 * g ij.2)
  calc
    pack r ((List.range a).map f) * pack r ((List.range b).map g) = ∑ ij ∈ s, terms ij := by
      rw [pack_range, pack_range]
      dsimp only [s]
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [terms]
      rw [Nat.mul_add, pow_add]
      ring
    _ = ∑ t ∈ Finset.range (a + b), ∑ ij ∈ s with ij.1 + ij.2 = t, terms ij :=
      (Finset.sum_fiberwise_of_maps_to hmaps terms).symm
    _ = pack r ((List.range (a + b)).map (blockCoeff a b f g)) := by
      rw [pack_range]
      apply Finset.sum_congr rfl
      intro t ht
      unfold blockCoeff
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      have hd := (Finset.mem_filter.mp hij).2
      simp only [terms, hd]

/-- A diagonal contains at most a terms, because the first input field
uniquely determines its partner on that diagonal. -/
theorem blockCoeff_bound (a b : ℕ) (f g : ℕ → ℕ) (t F G : ℕ)
    (hf : ∀ i < a, f i ≤ F) (hg : ∀ j < b, g j ≤ G) :
    blockCoeff a b f g t ≤ a * (F * G) := by
  let s := (Finset.range a ×ˢ Finset.range b).filter (fun ij : ℕ × ℕ => ij.1 + ij.2 = t)
  have hs (ij : ℕ × ℕ) (hi : ij ∈ s) : ij.1 < a ∧ ij.2 < b := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
    exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
  have hcard : s.card ≤ a := by
    rw [← Finset.card_range a]
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun ij h => Finset.mem_range.mpr (hs ij h).1
    · intro p hp q hq hfirst
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hsnd : p.2 = q.2 := by omega
      exact Prod.ext hfirst hsnd
  calc
    blockCoeff a b f g t = ∑ ij ∈ s, f ij.1 * g ij.2 := rfl
    _ ≤ ∑ _ij ∈ s, F * G := Finset.sum_le_sum fun ij hi =>
      Nat.mul_le_mul (hf _ (hs ij hi).1) (hg _ (hs ij hi).2)
    _ = s.card * (F * G) := by simp
    _ ≤ a * (F * G) := Nat.mul_le_mul_right _ hcard

/-- Read field t when all fields fit within the radix. -/
theorem pack_range_field (r n : ℕ) (f : ℕ → ℕ) (t : ℕ)
    (ht : t < n) (hf : ∀ i < n, f i < 2 ^ r) :
    (pack r ((List.range n).map f) >>> (r * t)) &&& (2 ^ r - 1) = f t := by
  let cs := (List.range n).map f
  have hcs : ∀ x ∈ cs, x < 2 ^ r := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hf i (List.mem_range.mp hi)
  change (pack r cs >>> (r * t)) &&& (2 ^ r - 1) = f t
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < r
  · rw [show decide (i < r) = true from decide_eq_true hi, Bool.and_true,
      pack_testBit r cs hcs t i hi]
    have hh : t < (List.range n).length := List.length_range.symm ▸ ht
    simp only [cs, List.getElem?_map, List.getElem?_eq_getElem hh, List.getElem_range,
      Option.map_some, Option.getD_some]
  · have hb := hf _ ht
    have hzero : (f t).testBit i = false := by
      by_contra h
      have hp : 2 ^ i ≤ f t :=
        Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr (Bool.eq_true_of_not_eq_false h))
      have hle : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
      exact (Nat.not_lt_of_ge (hle.trans hp)) hb
    simp [hi, hzero]

/-- Reversing the second sequence gathers the pairwise products into
the central field. -/
theorem central_block_coeff (n : ℕ) (f g : ℕ → ℕ) :
    blockCoeff n n f (fun i => g (n - 1 - i)) (n - 1) = ∑ i ∈ Finset.range n, f i * g i := by
  rw [blockCoeff, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  have hit := Finset.mem_range.mp hi
  have hj : n - 1 - i < n := by omega
  rw [Finset.sum_eq_single_of_mem (n - 1 - i) (Finset.mem_range.mpr hj)]
  · have hs : i + (n - 1 - i) = n - 1 := Nat.add_sub_cancel' (by omega)
    have hback : n - 1 - (n - 1 - i) = i := by omega
    simp [hs, hback]
  · intro j hj' hne
    exact if_neg (fun he => hne (by omega))

private theorem zip_map_add (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map f).zipWith (· + ·) (xs.map g) = xs.map (fun i => f i + g i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg ((f i + g i) :: ·) ih

/-- The two parity products can be added before extracting the central
field when the combined coefficient bound prevents any carry. -/
theorem combined_central_field (r n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ)
    (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hfit : n * (F * G + P * Q) < 2 ^ r) :
    let first := pack r ((List.range n).map f) *
      pack r ((List.range n).map (fun j => g (n - 1 - j)))
    let second := pack r ((List.range n).map p) *
      pack r ((List.range n).map (fun j => q (n - 1 - j)))
    (((first + second) >>> (r * (n - 1))) &&& (2 ^ r - 1)) =
      (∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i := by
  intro first second
  dsimp only [first, second]
  rw [pack_block_product, pack_block_product, pack_add _ _ _ (by simp), zip_map_add]
  rw [pack_range_field r (n + n) _ (n - 1) (by omega)]
  · rw [central_block_coeff, central_block_coeff]
  · intro i hi
    have hfg := blockCoeff_bound n n f (fun j => g (n - 1 - j)) i F G hf
      (fun j hj => hg _ (by omega))
    have hpq := blockCoeff_bound n n p (fun j => q (n - 1 - j)) i P Q hp
      (fun j hj => hq _ (by omega))
    exact (Nat.add_le_add hfg hpq).trans_lt (by simpa only [Nat.mul_add] using hfit)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Read the same subfield of every packed field with one shift and a
repeated mask. The mask rejects all positions where a shift could move
a bit across a field boundary. -/
theorem extract_field_band (r offset band : ℕ) (xs : List ℕ)
    (hr : 0 < r) (hfit : offset + band ≤ r) (hxs : ∀ x ∈ xs, x < 2 ^ r) :
    (pack r xs >>> offset) &&& pack r (List.replicate xs.length (2 ^ band - 1)) =
      pack r (xs.map fun x => (x >>> offset) &&& (2 ^ band - 1)) := by
  have hlimit : 2 ^ band ≤ 2 ^ r :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_left ..) hfit)
  have hsmall : 2 ^ band - 1 < 2 ^ r :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le hlimit
  have hm : ∀ x ∈ List.replicate xs.length (2 ^ band - 1), x < 2 ^ r := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact hsmall
  have hb : ∀ x ∈ xs.map (fun x => (x >>> offset) &&& (2 ^ band - 1)), x < 2 ^ r := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact Nat.and_lt_two_pow _ hsmall
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / r
  let t := i % r
  have ht : t < r := Nat.mod_lt _ hr
  have hi : i = r * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hi, Nat.testBit_and, pack_testBit _ _ hm j t ht, pack_testBit _ _ hb j t ht,
    List.getElem?_replicate, List.getElem?_map]
  by_cases hj : j < xs.length
  · simp only [if_pos hj, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      Nat.testBit_two_pow_sub_one, Nat.testBit_and]
    by_cases ht' : t < band
    · have ht0 : offset + t < r := by omega
      have hindex : offset + (r * j + t) = r * j + (offset + t) := by omega
      rw [show decide (t < band) = true from decide_eq_true ht', Bool.and_true, Bool.and_true,
        Nat.testBit_shiftRight, hindex, pack_testBit _ _ hxs j _ ht0,
        List.getElem?_eq_getElem hj, Option.getD_some, Nat.testBit_shiftRight]
    · simp [ht']
  · simp [hj, List.getElem?_eq_none (Nat.le_of_not_gt hj)]

private theorem pairedBlocks_bounds {b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b) :
    ∀ x ∈ (List.range count).map (fun i => 2 ^ b * odd i + even i), x < 2 ^ (2 * b) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have he := heven i (List.mem_range.mp hi)
  have ho := hodd i (List.mem_range.mp hi)
  have hp : 2 ^ b * (odd i + 1) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ ho
  rw [Nat.mul_add, mul_one] at hp
  rw [two_mul, pow_add]
  omega

theorem pairedBlocks_fit {w b count : ℕ} {even odd : ℕ → ℕ}
    (heven : ∀ i < count, even i < 2 ^ b) (hodd : ∀ i < count, odd i < 2 ^ b)
    (hfit : 2 * b * count ≤ w) : pairedBlocks b count even odd < 2 ^ w := by
  apply (pack_bound _ _ (pairedBlocks_bounds heven hodd)).trans_le
  exact Nat.pow_le_pow_right (by decide) (by simpa only [List.length_map, List.length_range] using hfit)

/-- Take either parity of a word using the same repeated block mask. -/
theorem pairedBlocks_extract (b count : ℕ) (even odd : ℕ → ℕ)
    (hb : 0 < b) (heven : ∀ i < count, even i < 2 ^ b)
    (hodd : ∀ i < count, odd i < 2 ^ b) :
    pairedBlocks b count even odd &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map even) ∧
    (pairedBlocks b count even odd >>> b) &&& evenBlockMask b count =
      pack (2 * b) ((List.range count).map odd) := by
  let xs := (List.range count).map (fun i => 2 ^ b * odd i + even i)
  have hxs : ∀ x ∈ xs, x < 2 ^ (2 * b) := pairedBlocks_bounds heven hodd
  constructor
  · have h := extract_field_band (2 * b) 0 b xs (by omega) (by omega) hxs
    simp only [Nat.shiftRight_zero, xs, List.length_map, List.length_range,
      List.map_map, Function.comp_def] at h
    change (pack (2 * b) xs &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (heven _ (List.mem_range.mp hi))]
  · have h := extract_field_band (2 * b) b b xs (by omega) (by omega) hxs
    simp only [xs, List.length_map, List.length_range, List.map_map, Function.comp_def] at h
    change ((pack (2 * b) xs >>> b) &&& evenBlockMask b count) = _
    rw [evenBlockMask, h]
    apply congrArg (pack (2 * b))
    apply List.map_congr_left
    intro i hi
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (heven _ (List.mem_range.mp hi)), Nat.add_zero,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hodd _ (List.mem_range.mp hi))]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

private theorem sum_pow_bit (s : Finset ℕ) (i : ℕ) :
    (∑ p ∈ s, 2 ^ p).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

/-- A set bit is represented by a one at the corresponding field's
least significant position. -/
def spreadBits (width : ℕ) (indices : Finset ℕ) : ℕ :=
  ∑ i ∈ indices, 2 ^ (width * i)

/-- Collect the bits after scattering them into separately spaced fields. -/
def collectBits (width count x : ℕ) : ℕ :=
  ((x * collector width count) >>> (width * (count - 1))) &&& (2 ^ count - 1)

private theorem mixed_digit_eq {r a b i j : ℕ} (hr : 0 < r) (hi : i < r) (hj : j < r)
    (he : r * a + i = r * b + j) : a = b ∧ i = j := by
  have hd : i = j := by
    have hm := congrArg (· % r) he
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hm
  subst j
  exact ⟨Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel he), rfl⟩

/-- The product has no carries. A term from input field i and multiplier
field j has remainder j modulo the field width. Its quotient equals
count - 1 exactly when i = j. -/
theorem collectBits_correct (width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) :
    collectBits width count (spreadBits width indices) = ∑ i ∈ indices, 2 ^ i := by
  let pairs := indices ×ˢ Finset.range count
  let exp : ℕ × ℕ → ℕ := fun p => width * (p.1 + (count - 1 - p.2)) + p.2
  have hinj : Set.InjOn exp ↑pairs := by
    intro a ha b hb he
    have hau := (Finset.mem_product.mp ha).2
    have hbu := (Finset.mem_product.mp hb).2
    have ha' := (Finset.mem_range.mp hau).trans_le hc
    have hb' := (Finset.mem_range.mp hbu).trans_le hc
    obtain ⟨hl, hr⟩ := mixed_digit_eq hw ha' hb' he
    have hf : a.1 = b.1 := by omega
    exact Prod.ext hf hr
  have hmul : spreadBits width indices * collector width count = ∑ p ∈ pairs.image exp, 2 ^ p := by
    rw [Finset.sum_image hinj]
    dsimp only [pairs]
    rw [Finset.sum_product]
    unfold spreadBits collector
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i him
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hjm
    dsimp only [exp]
    rw [← pow_add, Nat.mul_add, Nat.add_assoc]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [collectBits, hmul, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, sum_pow_bit, sum_pow_bit]
  constructor
  · rintro ⟨he, hj⟩
    obtain ⟨⟨i, p⟩, hp, hp'⟩ := Finset.mem_image.mp he
    obtain ⟨him, hpm⟩ := Finset.mem_product.mp hp
    have hpl := Finset.mem_range.mp hpm
    obtain ⟨hpair, hpos⟩ := mixed_digit_eq hw (hpl.trans_le hc) (hj.trans_le hc) hp'
    have hij : i = j := by omega
    exact hij ▸ him
  · intro hj
    have hjlt := hi j hj
    refine ⟨Finset.mem_image.mpr ⟨(j, j), Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr hjlt⟩, ?_⟩, hjlt⟩
    change width * (j + (count - 1 - j)) + j = width * (count - 1) + j
    rw [Nat.add_sub_cancel' (by omega : j ≤ count - 1)]

theorem word_low_after_shift (w x offset count : ℕ) (hfit : offset + count ≤ w) :
    (BitVec.ofNat w x >>> (BitVec.ofNat w offset).toNat) &&& BitVec.ofNat w (2 ^ count - 1) =
      BitVec.ofNat w ((x >>> offset) &&& (2 ^ count - 1)) := by
  have hoff : offset < 2 ^ w := (show offset ≤ w by omega).trans_lt Nat.lt_two_pow_self
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  by_cases h : i < count
  · have he : offset + i < w := by omega
    simp [h, he]
  · simp [h]

/-- Collect the spaced bits using registers for the input, multiplier,
target field offset, and the final low-bit mask. -/
def collectPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

theorem collectPackedBits_eval (w width count : ℕ) (indices : Finset ℕ)
    (hw : 0 < width) (hc : count ≤ width)
    (hi : ∀ i ∈ indices, i < count) (hfit : width * (count - 1) + count ≤ w) :
    let W := BitVec.ofNat w
    ((W (spreadBits width indices) * W (collector width count)) >>>
      (W (width * (count - 1))).toNat) &&& W (2 ^ count - 1) =
      W (∑ i ∈ indices, 2 ^ i) := by
  intro W
  dsimp only [W]
  rw [BitVec.ofNat_mul_ofNat, word_low_after_shift _ _ _ _ hfit]
  exact congrArg (BitVec.ofNat w) (collectBits_correct width count indices hw hc hi)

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

theorem Mem.putWords_outside {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) (i : ℕ)
    (hi : i < start ∨ start + xs.length ≤ i) : (m.putWords start xs).regs i = m.regs i := by
  induction xs generalizing m start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hi
    have he : i ≠ start := by omega
    have ht : i < start + 1 ∨ start + 1 + xs.length ≤ i := by omega
    rw [Mem.putWords, ih _ _ ht]
    simp [Mem.setReg, Function.update_of_ne he]

theorem Mem.putWords_at {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ)
    (i : ℕ) (hi : i < xs.length) : (m.putWords start xs).regs (start + i) =
      .word (BitVec.ofNat w xs[i]) := by
  induction xs generalizing m start i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero, Mem.putWords, Mem.putWords_outside _ _ _ _ (Or.inl (by omega))]
      simp [Mem.setReg]
    | succ i =>
      rw [Mem.putWords, show start + i.succ = (start + 1) + i by omega]
      exact ih _ _ i (by simpa using hi)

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

open scoped BigOperators

set_option maxHeartbeats 850000 in
theorem packMaskedBlocks_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (b n : ℕ) (f g p q : ℕ → ℕ) (F G P Q : ℕ) (hb : 0 < b) (hn : 0 < n)
    (hf : ∀ i < n, f i ≤ F) (hg : ∀ i < n, g i ≤ G)
    (hp : ∀ i < n, p i ≤ P) (hq : ∀ i < n, q i ≤ Q)
    (hF : F < 2 ^ b) (hG : G < 2 ^ b) (hP : P < 2 ^ b) (hQ : Q < 2 ^ b)
    (hcarry : n * (F * G + P * Q) < 2 ^ (2 * b))
    (hwidth : 2 * b * n ≤ w) :
    let W := BitVec.ofNat w
    let input := pairedBlocks b n f p
    let multipliers := pairedBlocks b n (fun i => g (n - 1 - i)) (fun i => q (n - 1 - i))
    let start := m.putWords 0 [input, multipliers, evenBlockMask b n, b,
      2 * b * (n - 1), 2 ^ (2 * b) - 1]
    let out := run junk packMaskedBlocks ω ⟨0, start, .running⟩ 12
    out.status = .halted ∧ out.mem.regs 0 =
      .word (W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W input multipliers start out
  let grev := fun i => g (n - 1 - i)
  let qrev := fun i => q (n - 1 - i)
  let mask := evenBlockMask b n
  let radix := 2 * b
  let off := radix * (n - 1)
  have hsmallF : ∀ i < n, f i < 2 ^ b := fun i h => (hf i h).trans_lt hF
  have hsmallP : ∀ i < n, p i < 2 ^ b := fun i h => (hp i h).trans_lt hP
  have hsmallG : ∀ i < n, grev i < 2 ^ b := fun i h => (hg _ (by omega)).trans_lt hG
  have hsmallQ : ∀ i < n, qrev i < 2 ^ b := fun i h => (hq _ (by omega)).trans_lt hQ
  have hinput : input < 2 ^ w := pairedBlocks_fit hsmallF hsmallP hwidth
  have hmult : multipliers < 2 ^ w := pairedBlocks_fit hsmallG hsmallQ hwidth
  have hsum : off + radix ≤ w := by
    change 2 * b * (n - 1) + 2 * b ≤ w
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    exact hwidth
  have hbb : b < 2 ^ w := (show b ≤ w by omega).trans_lt Nat.lt_two_pow_self
  have hshift (x : ℕ) (hx : x < 2 ^ w) : W x >>> (W b).toNat = W (x >>> b) := by
    apply BitVec.eq_of_toNat_eq
    have hx' : x >>> b < 2 ^ w := (Nat.shiftRight_le _ _).trans_lt hx
    simp only [W, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hbb, Nat.mod_eq_of_lt hx']
  obtain ⟨hinEven, hinOdd⟩ := pairedBlocks_extract b n f p hb hsmallF hsmallP
  obtain ⟨hmulEven, hmulOdd⟩ := pairedBlocks_extract b n grev qrev hb hsmallG hsmallQ
  have hiEven : W input &&& W mask = W (pack radix ((List.range n).map f)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hinEven
  have hiOdd : (W input >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map p)) := by
    rw [hshift _ hinput, ← BitVec.ofNat_and]
    exact congrArg W hinOdd
  have hsEven : W multipliers &&& W mask = W (pack radix ((List.range n).map grev)) := by
    rw [← BitVec.ofNat_and]
    exact congrArg W hmulEven
  have hsOdd : (W multipliers >>> (W b).toNat) &&& W mask = W (pack radix ((List.range n).map qrev)) := by
    rw [hshift _ hmult, ← BitVec.ofNat_and]
    exact congrArg W hmulOdd
  have hend :
      ((W (pack radix ((List.range n).map f)) * W (pack radix ((List.range n).map grev)) +
        W (pack radix ((List.range n).map p)) * W (pack radix ((List.range n).map qrev))) >>>
          (W off).toNat) &&& W (2 ^ radix - 1) =
        W ((∑ i ∈ Finset.range n, f i * g i) + ∑ i ∈ Finset.range n, p i * q i) := by
    simp only [W, BitVec.ofNat_mul_ofNat, ← BitVec.ofNat_add, word_low_after_shift _ _ _ _ hsum]
    exact congrArg W (combined_central_field radix n f g p q F G P Q hn hf hg hp hq hcarry)
  dsimp only [W, input, multipliers, radix, off, mask, grev, qrev] at hiEven hiOdd hsEven hsOdd hend
  simp [out, start, W, input, multipliers, run, Function.iterate_succ_apply', step,
    packMaskedBlocks, Mem.putWords, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
    hiEven, hiOdd, hsEven, hsOdd, hend]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

@[simp] theorem mem_bitSupport {x i : ℕ} : i ∈ bitSupport x ↔ x.testBit i = true := by
  simp [bitSupport]

theorem bitSupport_shiftLeft (x s : ℕ) :
    bitSupport (x <<< s) = (bitSupport x).image (· + s) := by
  ext i
  simp only [Finset.mem_image, mem_bitSupport, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hm⟩
    exact ⟨i - s, hm, Nat.sub_add_cancel hi⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by omega, by simpa only [Nat.add_sub_cancel] using hj⟩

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

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- The indices of the one bits, in the order used by the packed rows. -/
def selectedIndices (flags : List Bool) : Finset ℕ :=
  (Finset.range flags.length).filter (fun i => (flags[i]?.getD false) = true)

theorem mem_selectedIndices {flags : List Bool} {i : ℕ} :
    i ∈ selectedIndices flags ↔ i < flags.length ∧ flags[i]?.getD false = true := by
  simp [selectedIndices]

theorem spreadBits_spec (width : ℕ) (hwidth : 0 < width) (s : Finset ℕ) (i : ℕ) :
    (spreadBits width s).testBit i = true ↔ ∃ j ∈ s, width * j = i := by
  let f := fun j => width * j
  have hinj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hwidth e
  have he : spreadBits width s = ∑ j ∈ s.image f, 2 ^ j := by
    rw [Finset.sum_image hinj.injOn]
    rfl
  rw [he, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow,
    Finset.mem_image]

theorem pack_flag_value (width : ℕ) (hwidth : 0 < width) (flags : List Bool) :
    pack width (flags.map (fun b => if b then 1 else 0)) = spreadBits width (selectedIndices flags) := by
  let xs := flags.map (fun b => if b then 1 else 0)
  have hwidth' : width ≠ 0 := hwidth.ne'
  have hbound : ∀ a ∈ xs, a < 2 ^ width := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    cases b
    · simpa only [Bool.false_eq_true, if_false] using Nat.two_pow_pos width
    · simpa only [if_true] using Nat.one_lt_two_pow hwidth'
  change pack width xs = spreadBits width (selectedIndices flags)
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / width
  let t := i % width
  have ht : t < width := Nat.mod_lt _ hwidth
  have hi : i = width * j + t := by
    dsimp only [j, t]
    rw [Nat.add_comm, Nat.mod_add_div]
  apply Bool.eq_iff_iff.mpr
  rw [hi, pack_testBit _ _ hbound j t ht, spreadBits_spec _ hwidth]
  have htst : (xs[j]?.getD 0).testBit t = true ↔
      j ∈ selectedIndices flags ∧ t = 0 := by
    simp only [xs, List.getElem?_map, mem_selectedIndices]
    by_cases hj : j < flags.length
    · rw [List.getElem?_eq_getElem hj]
      cases flags[j] <;> simp [hj, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      simp [hj]
  rw [htst]
  constructor
  · rintro ⟨hmem, ht0⟩
    exact ⟨j, hmem, by rw [ht0, Nat.add_zero]⟩
  · rintro ⟨k, hk, he⟩
    have ht0 : t = 0 := by
      have hd := congrArg (· % width) he
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, eq_comm] using hd
    rw [ht0, Nat.add_zero] at he
    have hjk := Nat.eq_of_mul_eq_mul_left hwidth he
    exact ⟨hjk ▸ hk, ht0⟩

set_option maxHeartbeats 900000 in
theorem reorderPackedBits_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width offset x : ℕ) (positions : List ℕ) (hoffset : offset < width)
    (hfit : 2 * offset ≤ width) (hx : x < 2 ^ offset)
    (hwidth : width ≤ w) (hword : width * positions.length ≤ w)
    (hcount : positions.length ≤ width)
    (hpositions : ∀ p ∈ positions, p ≤ offset) :
    let n := positions.length
    let W := BitVec.ofNat w
    let start := m.putWords 0 [x, pack width (positions.map fun p => 2 ^ (offset - p)),
      offset, ones width n, collector width n, width * (n - 1), 2 ^ n - 1]
    let f := run junk reorderPackedBits ω ⟨0, start, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (W (FusionTrie.project positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro n W start f
  let flags := positions.map x.testBit
  let indices := selectedIndices flags
  let scattered := W (spreadBits width indices)
  have hpos : 0 < width := (Nat.zero_le offset).trans_lt hoffset
  have hlen : flags.length = n := List.length_map _
  have hi : ∀ i ∈ indices, i < n := fun i h => hlen ▸ (mem_selectedIndices.mp h).1
  have hp : n - 1 + 1 = n ∨ n = 0 := by omega
  have hfinal : width * (n - 1) + n ≤ w := by
    rcases hp with he | he
    · have hh : width * (n - 1) + width ≤ w := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, he]
        exact hword
      exact (Nat.add_le_add_left hcount _).trans hh
    · simp [he]
  have hscat : W (pack width (positions.map fun p => if x.testBit p then 1 else 0)) =
      scattered := by
    apply congrArg W
    simpa only [indices, flags, List.map_map, Function.comp_def] using pack_flag_value width hpos flags
  have hprojNat : (∑ i ∈ indices, 2 ^ i) = FusionTrie.project positions x.testBit := by
    have he := pack_flag_value 1 Nat.one_pos flags
    simpa only [indices, flags, List.map_map, Function.comp_def, FusionTrie.project,
      spreadBits, Nat.one_mul] using he.symm
  have hsc := (scatterPackedBits_eval w width offset x positions hoffset hfit hx hwidth hword hpositions).trans hscat
  have hcol := (collectPackedBits_eval w width n indices hpos hcount hi hfinal).trans
    (congrArg W hprojNat)
  dsimp only [n, W, scattered] at hsc hcol
  simp [f, start, n, W, run, Function.iterate_succ_apply', step, reorderPackedBits, Mem.setReg,
    Function.update, Mem.putWords, BinOp.eval, -BitVec.toNat_ofNat, hsc, hcol]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem bitSupport_sum_disjoint (s : Finset ℕ) (f : ℕ → ℕ)
    (h : (↑s : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i))) :
    bitSupport (∑ i ∈ s, f i) = s.biUnion (fun i => bitSupport (f i)) := by
  have he : (∑ j ∈ s.biUnion (fun i => bitSupport (f i)), 2 ^ j) = ∑ i ∈ s, f i := by
    rw [Finset.sum_biUnion h]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_toFinset_bitIndices_two_pow (f i)
  rw [← he, bitSupport, Finset.toFinset_bitIndices_sum_two_pow]

theorem mem_blockBits {b x i j : ℕ} :
    j ∈ bitSupport (blockBits b x i) ↔ j < b ∧ x.testBit (b * i + j) = true := by
  simp only [blockBits, mem_bitSupport, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff, decide_eq_true_eq, and_comm]

theorem mem_shifted_block {b x i s j : ℕ} :
    j ∈ bitSupport (blockBits b x i <<< s) ↔
      ∃ k < b, x.testBit (b * i + k) = true ∧ k + s = j := by
  rw [bitSupport_shiftLeft, Finset.mem_image]
  simp only [mem_blockBits, and_assoc]

/-- Disjoint shifted supports of the significance mask certify exact
movement of every selected input bit during the first packing stage. -/
theorem sparsePack_testBit (b n mask x p : ℕ) (shift : ℕ → ℕ) (hb : 0 < b)
    (hp : p / b < n) (hmask : mask.testBit p = true)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i))) :
    (sparsePack b n mask x shift).testBit (p % b + shift (p / b)) = x.testBit p := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsubset (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro v hv
    obtain ⟨j, hj, ht, hpos⟩ := mem_shifted_block.mp hv
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at ht
    exact mem_shifted_block.mpr ⟨j, hj, ht.2, hpos⟩
  have hdf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono (hsubset i) (hsubset j)
  let i := p / b
  let t := p % b
  have ht : t < b := Nat.mod_lt _ hb
  have hpos : b * i + t = p := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have him : i ∈ Finset.range n := Finset.mem_range.mpr hp
  have hv : t + shift i ∈ bitSupport (g i) :=
    mem_shifted_block.mpr ⟨t, ht, hpos.symm ▸ hmask, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [← mem_bitSupport]
  change t + shift i ∈ bitSupport (∑ j ∈ Finset.range n, f j) ↔ _
  rw [bitSupport_sum_disjoint (Finset.range n) f hdf, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hm⟩
    have he : j = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdis hj him hne)) (hsubset j hm) hv
    subst j
    obtain ⟨k, hk, hx, hki⟩ := mem_shifted_block.mp hm
    have heq : k = t := Nat.add_right_cancel hki
    rw [heq, hpos, Nat.testBit_and, hmask, Bool.and_true] at hx
    exact hx
  · intro hx
    refine ⟨i, him, mem_shifted_block.mpr ⟨t, ht, ?_, rfl⟩⟩
    rw [hpos, Nat.testBit_and, hx, hmask, Bool.and_self]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

theorem blockBits_lt (b x i : ℕ) : blockBits b x i < 2 ^ b := by
  unfold blockBits
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_blockBits (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (b * n)) :
    pack b ((List.range n).map (blockBits b x)) = x := by
  let xs := (List.range n).map (blockBits b x)
  have hxs : ∀ z ∈ xs, z < 2 ^ b := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact blockBits_lt _ _ _
  change pack b xs = x
  apply Nat.eq_of_testBit_eq
  intro v
  let j := v / b
  let t := v % b
  have ht : t < b := Nat.mod_lt _ hb
  have hv : v = b * j + t := (Nat.mod_add_div v b).symm.trans (Nat.add_comm _ _)
  rw [hv, pack_testBit b xs hxs j t ht]
  by_cases hj : j < n
  · have hlen : j < (List.range n).length := by simpa using hj
    simp only [xs, List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem_range,
      Option.map_some, Option.getD_some, blockBits, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.and_true]
  · have hlen : (List.range n).length ≤ j := by simpa using Nat.le_of_not_gt hj
    have hle : b * n ≤ b * j + t :=
      (Nat.mul_le_mul_left b (Nat.le_of_not_gt hj)).trans (Nat.le_add_right _ _)
    have hp : x < 2 ^ (b * j + t) := hx.trans_le (Nat.pow_le_pow_right (by decide) hle)
    simp only [xs, List.getElem?_map, List.getElem?_eq_none hlen, Option.map_none, Option.getD_none,
      Nat.zero_testBit, Nat.testBit_lt_two_pow hp]

/-- Combining adjacent blocks is exactly a raw word split at twice the
individual block width. -/
theorem pairedBlocks_of_word (b n x : ℕ) (hb : 0 < b) (hx : x < 2 ^ (2 * b * n)) :
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) = x := by
  calc
    pairedBlocks b n (fun i => blockBits b x (2 * i)) (fun i => blockBits b x (2 * i + 1)) =
      pack (2 * b) ((List.range n).map (blockBits (2 * b) x)) := by
        unfold pairedBlocks
        apply congrArg (pack (2 * b))
        apply List.map_congr_left
        intro i hi
        have h₁ : b * (2 * i) = 2 * b * i := by ring
        have h₂ : b * (2 * i + 1) = 2 * b * i + b := by ring
        simp only [blockBits, h₁, h₂, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        rw [pow_add, ← Nat.div_div_eq_div_mul]
        let B := 2 ^ b
        let z := x / 2 ^ (2 * b * i)
        change B * (z / B % B) + z % B = z % 2 ^ (2 * b)
        rw [two_mul b, pow_add]
        change B * (z / B % B) + z % B = z % (B * B)
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd z (dvd_mul_right B B)]
        exact Nat.div_add_mod _ _
    _ = x := pack_blockBits _ _ _ (by omega) hx

theorem sum_pairs (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f (2 * i)) + (∑ i ∈ Finset.range n, f (2 * i + 1)) =
      ∑ i ∈ Finset.range (2 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    ac_rfl

/-- The two convolution sums are the even and odd terms of the same
sparse packing. Neither parity requires a traversal at query time. -/
theorem parity_sums_sparsePack (b n mask x : ℕ) (shift : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i) * 2 ^ shift (2 * i)) +
    (∑ i ∈ Finset.range n, blockBits b (x &&& mask) (2 * i + 1) * 2 ^ shift (2 * i + 1)) =
    sparsePack b (2 * n) mask x shift := by
  simpa only [sparsePack, Nat.shiftLeft_eq] using
    sum_pairs n (fun i => blockBits b (x &&& mask) i * 2 ^ shift i)

theorem sparsePack_bound {b n mask x offset : ℕ} (shift : ℕ → ℕ)
    (hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits b mask i <<< shift i)))
    (hshift : ∀ i < n, b + shift i ≤ offset) :
    sparsePack b n mask x shift < 2 ^ offset := by
  let f := fun i => blockBits b (x &&& mask) i <<< shift i
  let g := fun i => blockBits b mask i <<< shift i
  have hsub (i : ℕ) : bitSupport (f i) ⊆ bitSupport (g i) := by
    intro j hj
    obtain ⟨p, hp, hb, he⟩ := mem_shifted_block.mp hj
    rw [Nat.testBit_and, Bool.and_eq_true_iff] at hb
    exact mem_shifted_block.mpr ⟨p, hp, hb.2, he⟩
  have hf : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => bitSupport (f i)) :=
    fun i hi j hj hne => (hdis hi hj hne).mono (hsub i) (hsub j)
  have hsup : ∀ v ∈ bitSupport (sparsePack b n mask x shift), v < offset := by
    intro v hv
    change v ∈ bitSupport (∑ i ∈ Finset.range n, f i) at hv
    rw [bitSupport_sum_disjoint _ _ hf, Finset.mem_biUnion] at hv
    obtain ⟨i, hi, hm⟩ := hv
    obtain ⟨t, ht, _, rfl⟩ := mem_shifted_block.mp hm
    have hs := hshift i (Finset.mem_range.mp hi)
    omega
  have he : sparsePack b n mask x shift % 2 ^ offset = sparsePack b n mask x shift := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    cases hi : (sparsePack b n mask x shift).testBit i with
    | false => simp
    | true => simp [hsup i (mem_bitSupport.mpr hi)]
  rw [← he]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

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

/-- Check an instruction and its program counter together in one pass. -/
def checkLinkedFragment (code : Program) (ret : ℕ) : Bool :=
  let len := code.length
  code.zipIdx.all fun p => decide (p.1.inside len p.2 ∧ p.1.destination ≠ some ret)

theorem checkLinkedFragment_sound {code : Program} {ret : ℕ}
    (h : checkLinkedFragment code ret = true) : ClosedFragment code ∧ PrivateRegister code ret := by
  have valid (ins : Instr) (pc : ℕ) (hm : (ins, pc) ∈ code.zipIdx) :
      ins.inside code.length pc ∧ ins.destination ≠ some ret :=
    of_decide_eq_true (List.all_eq_true.mp h (ins, pc) hm)
  constructor
  · intro pc hp
    exact (valid code[pc] pc (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp))).1
  · intro ins hm
    obtain ⟨pc, hp, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (valid code[pc] pc (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp))).2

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

/-- A trace can be linked through any nonzero register that its
fragments never write. The standalone runs themselves are unchanged. -/
theorem FragmentSequenceTrace.retarget {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret nextRet : ℕ} {codes : List Program} {T : ℕ} {m out : Mem w}
    (tr : FragmentSequenceTrace junk ω ret codes T m out)
    (hframe : ∀ code ∈ codes, PrivateRegister code nextRet)
    (hret : m.regs nextRet ≠ .word 0) :
    FragmentSequenceTrace junk ω nextRet codes T m out := by
  induction tr with
  | nil m => exact .nil m
  | @cons code rest m out t T hp hc _ _ hh tail ih =>
    have hcode := hframe code (by simp)
    have hafter : (run junk code ω ⟨0, m, .running⟩ t).mem.regs nextRet ≠ .word 0 := by
      rw [run_private_register junk ω hcode]
      exact hret
    have htail : ∀ p ∈ rest, PrivateRegister p nextRet :=
      fun p hp => hframe p (List.mem_cons_of_mem _ hp)
    exact .cons hp hc hcode hret hh (ih htail hafter)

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

/-- A finite write-set check supplies frame conditions even for routines
with occasional writes to high registers. -/
def writesAmong (code : Program) (registers : List ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun j => decide (j ∈ registers))).getD true

theorem run_preserves_outside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {registers : List ℕ} (h : writesAmong code registers = true)
    (start : Config w) (t j : ℕ) (hj : j ∉ registers) :
    (run junk code ω start t).mem.regs j = start.mem.regs j := by
  apply run_private_register junk ω _ start t
  intro ins hi he
  have hc := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at hc
  exact hj hc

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

namespace DynStrings.Supplement

namespace FusionFields

attribute [local irreducible] run

open scoped BigOperators

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.first_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 ((x &&& L.mask) :: L.firstWords)
    let f := run junk packMaskedBlocks ω ⟨0, s, .running⟩ 12
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (L.packed x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let u := x &&& L.mask
  let b := L.blockWidth
  let n := L.pairs
  let f0 := fun i => blockBits b u (2 * i)
  let f1 := fun i => blockBits b u (2 * i + 1)
  let g0 := fun i => 2 ^ L.shift (2 * i)
  let g1 := fun i => 2 ^ L.shift (2 * i + 1)
  let B := 2 ^ b - 1
  let G := 2 ^ L.maxShift
  have hu : u < 2 ^ (2 * b * n) := Nat.and_lt_two_pow _ h.mask_fit
  have hpair := pairedBlocks_of_word b n u h.block_pos hu
  have hf0 (i : ℕ) : f0 i ≤ B := by
    have t : f0 i < 2 ^ b := by
      dsimp only [f0, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hf1 (i : ℕ) : f1 i ≤ B := by
    have t : f1 i < 2 ^ b := by
      dsimp only [f1, blockBits]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact Nat.le_sub_one_of_lt t
  have hg0 (i : ℕ) (hi : i < n) : g0 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hg1 (i : ℕ) (hi : i < n) : g1 i ≤ G :=
    Nat.pow_le_pow_right (by decide) (h.shifts_fit _ (by omega))
  have hB : B < 2 ^ b := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have hG : G < 2 ^ b := Nat.pow_lt_pow_right (by decide) h.maxShift_lt
  let input := pairedBlocks b n f0 f1
  let mult := pairedBlocks b n (fun i => g0 (n - 1 - i)) (fun i => g1 (n - 1 - i))
  let expected := m.putWords 0 [input, mult, evenBlockMask b n, b, 2 * b * (n - 1), 2 ^ (2 * b) - 1]
  let v := run junk packMaskedBlocks ω ⟨0, expected, .running⟩ 12
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w ((∑ i ∈ Finset.range n, f0 i * g0 i) +
        ∑ i ∈ Finset.range n, f1 i * g1 i)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    packMaskedBlocks_correct junk ω m b n f0 g0 f1 g1 B G B G h.block_pos h.pairs_pos
      (fun i _ => hf0 i) hg0 (fun i _ => hf1 i) hg1 hB hG hB hG h.carry_bound h.input_fit
  have hsum : (∑ i ∈ Finset.range n, f0 i * g0 i) + (∑ i ∈ Finset.range n, f1 i * g1 i) =
      L.packed x := parity_sums_sparsePack b n L.mask x L.shift
  have hpair' : input = u := hpair
  have hstart : expected = s := by
    dsimp only [expected, s, ProjectionLayout.firstWords]
    rw [hpair'] <;> rfl
  have hrun : v = f := congrArg
    (fun mem => run junk packMaskedBlocks ω ⟨0, mem, .running⟩ 12) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) hsum), hout.2.2⟩

set_option maxHeartbeats 1200000 in
theorem ProjectionLayout.Valid.second_correct {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (x : ℕ) :
    let s := m.putWords 0 (L.packed x :: L.secondWords)
    let f := run junk reorderPackedBits ω ⟨0, s, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro s f
  let b := L.blockWidth
  have hm : L.moved.length = L.positions.length := List.length_map _
  have hshift : ∀ i < 2 * L.pairs, b + L.shift i ≤ L.bitOffset :=
    fun i hi => (Nat.add_le_add_left (h.shifts_fit i hi) _).trans h.packed_fit
  have hp : L.packed x < 2 ^ L.bitOffset := sparsePack_bound L.shift h.disjoint hshift
  have hmove (p : ℕ) (hp : p ∈ L.positions) :
      p % b + L.shift (p / b) ≤ L.bitOffset := by
    have hb : p % b < b := Nat.mod_lt p h.block_pos
    exact (Nat.add_le_add_right hb.le _).trans (hshift (p / b) (h.support p hp).1)
  have hpm : ∀ j ∈ L.moved, j ≤ L.bitOffset := by
    intro j hj
    obtain ⟨p, hi, rfl⟩ := List.mem_map.mp hj
    exact hmove p hi
  let vals := L.moved.length
  let expected := m.putWords 0 [L.packed x, pack L.flagsWidth (L.moved.map fun p => 2 ^ (L.bitOffset - p)),
    L.bitOffset, ones L.flagsWidth vals, collector L.flagsWidth vals,
    L.flagsWidth * (vals - 1), 2 ^ vals - 1]
  let v := run junk reorderPackedBits ω ⟨0, expected, .running⟩ 7
  have hout : v.status = .halted ∧ v.mem.regs 0 =
      .word (BitVec.ofNat w (FusionTrie.project L.moved (L.packed x).testBit)) ∧
      v.mem.heap = m.heap ∧ v.mem.next = m.next ∧ v.mem.coin = m.coin :=
    reorderPackedBits_correct junk ω m L.flagsWidth L.bitOffset (L.packed x) L.moved
      h.offset_lt h.scatter_fit hp h.flags_fit (by simpa only [hm] using h.width_fit)
      (by simpa only [hm] using h.count_fit) hpm
  have ht : FusionTrie.project L.moved (L.packed x).testBit =
      FusionTrie.project L.positions x.testBit := by
    simp only [FusionTrie.project, ProjectionLayout.moved, List.map_map, Function.comp_def]
    apply congrArg (pack 1)
    apply List.map_congr_left
    intro p hp
    have hx := h.support p hp
    rw [show (L.packed x).testBit (p % b + L.shift (p / b)) = x.testBit p from
      sparsePack_testBit b (2 * L.pairs) L.mask x p L.shift h.block_pos hx.1 hx.2 h.disjoint]
  have hstart : expected = s := by
    dsimp only [expected, vals, s, ProjectionLayout.secondWords]
    rw [hm]
  have hrun : v = f := congrArg
    (fun mem => run junk reorderPackedBits ω ⟨0, mem, .running⟩ 7) hstart
  rw [← hrun]
  exact ⟨hout.1, hout.2.1.trans (congrArg (fun n => Val.word (BitVec.ofNat w n)) ht), hout.2.2⟩

end FusionFields
end DynStrings.Supplement

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {x : ℕ}
    (h : ProjectionReady a L x) (hreg : ∀ r, 10 ≤ r → b.regs r = a.regs r) :
    ProjectionReady b L x := by
  constructor
  · intro i hi
    rw [hreg _ (Nat.le_add_right ..)]
    exact h.first i hi
  · intro i hi
    rw [hreg _ (by omega)]
    exact h.second i hi
  · rw [hreg _ (by decide), h.mask]
  · rw [hreg _ (by decide), h.input]
  · rw [hreg _ (by decide)]
    exact h.ret

set_option maxHeartbeats 500000 in
private theorem loadFirstProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (h : ProjectionReady m L x) :
    run junk loadFirstProjection ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 0 ((x &&& L.mask) :: L.firstWords), .halted⟩ := by
  have h0 := h.first 0 (by simp [ProjectionLayout.firstWords])
  have h1 := h.first 1 (by simp [ProjectionLayout.firstWords])
  have h2 := h.first 2 (by simp [ProjectionLayout.firstWords])
  have h3 := h.first 3 (by simp [ProjectionLayout.firstWords])
  have h4 := h.first 4 (by simp [ProjectionLayout.firstWords])
  simp [ProjectionLayout.firstWords] at h0 h1 h2 h3 h4
  simp [loadFirstProjection, run, Function.iterate_succ_apply', step, h.mask, h.input,
    h0, h1, h2, h3, h4, ProjectionLayout.firstWords, Mem.putWords, Mem.setReg,
    Function.update, BinOp.eval, BitVec.ofNat_and]

set_option maxHeartbeats 500000 in
private theorem loadSecondProjection_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (h : ProjectionReady m L x) :
    run junk loadSecondProjection ω ⟨0, m, .running⟩ 7 =
      ⟨6, m.putWords 1 L.secondWords, .halted⟩ := by
  have h0 := h.second 0 (by simp [ProjectionLayout.secondWords])
  have h1 := h.second 1 (by simp [ProjectionLayout.secondWords])
  have h2 := h.second 2 (by simp [ProjectionLayout.secondWords])
  have h3 := h.second 3 (by simp [ProjectionLayout.secondWords])
  have h4 := h.second 4 (by simp [ProjectionLayout.secondWords])
  have h5 := h.second 5 (by simp [ProjectionLayout.secondWords])
  simp [ProjectionLayout.secondWords] at h0 h1 h2 h3 h4 h5
  simp [loadSecondProjection, run, Function.iterate_succ_apply', step,
    h0, h1, h2, h3, h4, h5, ProjectionLayout.secondWords, Mem.putWords, Mem.setReg,
    Function.update, BinOp.eval]

-- The linked code itself can be reused as a standalone subroutine.
theorem projectKey_checks : ClosedFragment projectKey ∧ PrivateRegister projectKey 31 :=
  checkLinkedFragment_sound (by decide)

theorem projectKey_low : writesBelow projectKey 10 = true := by decide

theorem projectKey_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x : ℕ) (hV : L.Valid w)
    (h : ProjectionReady m L x) :
    let out := run junk projectKey ω ⟨0, m, .running⟩ 34
    out.status = .halted ∧ out.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  let a := run junk loadFirstProjection ω ⟨0, m, .running⟩ 7
  let b := run junk packMaskedBlocks ω ⟨0, a.mem, .running⟩ 12
  let c := run junk loadSecondProjection ω ⟨0, b.mem, .running⟩ 7
  let d := run junk reorderPackedBits ω ⟨0, c.mem, .running⟩ 7
  have ha := loadFirstProjection_correct junk ω m L x h
  have ha' : a.mem = m.putWords 0 ((x &&& L.mask) :: L.firstWords) := congrArg Config.mem ha
  have hb : b.status = .halted ∧ b.mem.regs 0 = .word (BitVec.ofNat w (L.packed x)) ∧
      b.mem.heap = m.heap ∧ b.mem.next = m.next ∧ b.mem.coin = m.coin := by
    simpa only [b, ha'] using hV.first_correct junk ω m x
  have hpa : ProjectionReady a.mem L x := h.copy
    (run_preserves_high junk ω (show writesBelow loadFirstProjection 10 = true by decide) _ 7)
  have hpb : ProjectionReady b.mem L x := hpa.copy
    (run_preserves_high junk ω (show writesBelow packMaskedBlocks 10 = true by decide) _ 12)
  have hc := loadSecondProjection_correct junk ω b.mem L x hpb
  have hc' : c.mem = b.mem.putWords 0 (L.packed x :: L.secondWords) := by
    change (run junk loadSecondProjection ω ⟨0, b.mem, .running⟩ 7).mem = _
    rw [hc]
    change b.mem.putWords 1 L.secondWords = (b.mem.setReg 0 (.word (BitVec.ofNat w (L.packed x)))).putWords 1 L.secondWords
    rw [← hb.2.1, Mem.setReg_self_value]
  have hpc : ProjectionReady c.mem L x := hpb.copy
    (run_preserves_high junk ω (show writesBelow loadSecondProjection 10 = true by decide) _ 7)
  have hd : d.status = .halted ∧
      d.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)) ∧
      d.mem.heap = b.mem.heap ∧ d.mem.next = b.mem.next ∧ d.mem.coin = b.mem.coin := by
    simpa only [d, hc'] using hV.second_correct junk ω b.mem x
  have haH : a.status = .halted := congrArg Config.status ha
  have hcH : c.status = .halted := congrArg Config.status hc
  have checksA : ClosedFragment loadFirstProjection ∧ PrivateRegister loadFirstProjection 30 :=
    checkLinkedFragment_sound (by decide)
  have checksB : ClosedFragment packMaskedBlocks ∧ PrivateRegister packMaskedBlocks 30 :=
    checkLinkedFragment_sound (by decide)
  have checksC : ClosedFragment loadSecondProjection ∧ PrivateRegister loadSecondProjection 30 :=
    checkLinkedFragment_sound (by decide)
  have checksD : ClosedFragment reorderPackedBits ∧ PrivateRegister reorderPackedBits 30 :=
    checkLinkedFragment_sound (by decide)
  have tr : FragmentSequenceTrace junk ω 30 projectionStages 33 m d.mem :=
    .cons (by decide) checksA.1 checksA.2 h.ret haH <|
    .cons (by decide) checksB.1 checksB.2 hpa.ret hb.1 <|
    .cons (by decide) checksC.1 checksC.2 hpb.ret hcH <|
    .cons (by decide) checksD.1 checksD.2 hpc.ret hd.1 (.nil _)
  have hf : run junk projectKey ω ⟨0, m, .running⟩ 34 =
      ⟨(linkSequence 30 0 projectionStages).length, d.mem, .halted⟩ := tr.halt junk ω 30
  dsimp only
  rw [hf]
  exact ⟨rfl, hd.2.1, hd.2.2.1.trans hb.2.2.1, hd.2.2.2.1.trans hb.2.2.2.1,
    hd.2.2.2.2.trans hb.2.2.2.2⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem KeyBlock.copy {w : ℕ} {a b : Mem w} {addr : ℕ} {keys : List ℕ}
    (h : KeyBlock a addr keys) (he : b.heap = a.heap) : KeyBlock b addr keys := by
  constructor
  · rw [he]
    exact h.contents
  · exact h.word_fit

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

set_option maxHeartbeats 500000 in
private theorem loadMatchRows_words {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (xs : List ℕ) (hlen : xs.length = 5) (h : WordBundle m 21 xs) :
    run junk loadMatchRows ω ⟨0, m, .running⟩ 6 = ⟨5, m.putWords 1 xs, .halted⟩ := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
    simp at hlen
  subst rest
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have h4 := h 4 (by simp)
  simp at h0 h1 h2 h3 h4
  simp [loadMatchRows, run, Function.iterate_succ_apply', step, h0, h1, h2, h3, h4,
    Mem.putWords, Mem.setReg, Function.update]

/-- A zero result applies to the empty table. Otherwise the row has
the unique key matching the query in the compressed trie. -/
def MatchAnswer {w : ℕ} (keys : List ℕ) (x : ℕ) (out : Val w) : Prop :=
  (keys = [] ∧ out = .word 0) ∨
    ∃ (i : ℕ) (hi : i < keys.length), out = .word (BitVec.ofNat w (i + 1)) ∧
      FusionTrie.Matches keys.toFinset x keys[i]

set_option maxHeartbeats 1300000 in
theorem match_trace_words {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys : List ℕ) (x : ℕ) (xs : List ℕ)
    (hlen : xs.length = 5)
    (hV : L.Valid w) (hproject : ProjectionReady m L x)
    (hrows : WordBundle m 21 xs) (hret : m.regs 31 ≠ .word 0)
    (hmatch : ∀ (a : Mem w),
      let s := a.putWords 0 (FusionTrie.project L.positions x.testBit :: xs)
      let f := run junk matchRows ω ⟨0, s, .running⟩ 15
      f.status = .halted ∧ MatchAnswer keys x (f.mem.regs 0) ∧
        f.mem.heap = a.heap ∧ f.mem.next = a.next ∧ f.mem.coin = a.coin) :
    ∃ out,
      FragmentSequenceTrace junk ω 31 matchStages 55 m out ∧ MatchAnswer keys x (out.regs 0) ∧
      (∀ r, 10 ≤ r → out.regs r = m.regs r) ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin := by
  let a := run junk projectKey ω ⟨0, m, .running⟩ 34
  let b := run junk loadMatchRows ω ⟨0, a.mem, .running⟩ 6
  let c := run junk matchRows ω ⟨0, b.mem, .running⟩ 15
  have ha := projectKey_correct junk ω m L x hV hproject
  have haHi := run_preserves_high junk ω projectKey_low ⟨0, m, .running⟩ 34
  have hbRows : WordBundle a.mem 21 xs := by
    intro i hi
    rw [haHi _ (by omega)]
    exact hrows i hi
  have hb := loadMatchRows_words junk ω a.mem xs hlen hbRows
  have hbMem : b.mem = a.mem.putWords 0 (FusionTrie.project L.positions x.testBit :: xs) := by
    change (run junk loadMatchRows ω ⟨0, a.mem, .running⟩ 6).mem = _
    rw [hb]
    change a.mem.putWords 1 xs =
      (a.mem.setReg 0 (.word (BitVec.ofNat w (FusionTrie.project L.positions x.testBit)))).putWords 1
        xs
    rw [← ha.2.1, Mem.setReg_self_value]
  have hbHi := run_preserves_high junk ω
    (show writesBelow loadMatchRows 10 = true by decide) ⟨0, a.mem, .running⟩ 6
  have hc : c.status = .halted ∧ MatchAnswer keys x (c.mem.regs 0) ∧
      c.mem.heap = a.mem.heap ∧ c.mem.next = a.mem.next ∧ c.mem.coin = a.mem.coin := by
    simpa only [c, hbMem] using hmatch a.mem
  have hcHi := run_preserves_high junk ω
    (show writesBelow matchRows 10 = true by decide) ⟨0, b.mem, .running⟩ 15
  have hhi (r : ℕ) (hr : 10 ≤ r) : c.mem.regs r = m.regs r :=
    (hcHi r hr).trans ((hbHi r hr).trans (haHi r hr))
  have haRet : a.mem.regs 31 ≠ .word 0 := by rw [haHi _ (by decide)]; exact hret
  have hbRet : b.mem.regs 31 ≠ .word 0 := by rw [hbHi _ (by decide), haHi _ (by decide)]; exact hret
  have bCheck : ClosedFragment loadMatchRows ∧ PrivateRegister loadMatchRows 31 :=
    checkLinkedFragment_sound (by decide)
  have cCheck : ClosedFragment matchRows ∧ PrivateRegister matchRows 31 :=
    checkLinkedFragment_sound (by decide)
  have tr : FragmentSequenceTrace junk ω 31 matchStages 55 m c.mem :=
    .cons (by decide) projectKey_checks.1 projectKey_checks.2 hret ha.1 <|
    .cons (by decide) bCheck.1 bCheck.2 haRet (congrArg Config.status hb) <|
    .cons (by decide) cCheck.1 cCheck.2 hbRet hc.1 (.nil _)
  exact ⟨c.mem, tr, hc.2.1, hhi, hc.2.2.1.trans ha.2.2.1,
    hc.2.2.2.1.trans ha.2.2.2.1, hc.2.2.2.2.trans ha.2.2.2.2⟩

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

open FusionTrie

attribute [local irreducible] run

theorem fixedMatchWords_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (keys columns : List ℕ) (x r : ℕ)
    (hcols : Covers keys.toFinset columns) (hwidth : columns.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w) :
    let start := m.putWords 0 (project columns x.testBit :: fixedMatchWords keys columns r)
    let out := run junk matchRows ω ⟨0, start, .running⟩ 15
    out.status = .halted ∧ MatchAnswer keys x (out.mem.regs 0) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro start out
  by_cases hne : keys = []
  · subst keys
    let q := project columns x.testBit
    have hq : q < 2 ^ (r - 1) :=
      (project_bound columns x.testBit).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hr : 0 < r := by omega
    have h := matchRows_correct junk ω m r q [] [] hr hrw (by simp) rfl hq (by simp) (by simp)
    obtain ⟨hh, hm, hn, hc, k, hk, ho, _, _⟩ := h
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨hh, Or.inl ⟨rfl, ho⟩, hm, hn, hc⟩
  · obtain ⟨hhalt, hheap, hnext, hcoin, hmatch⟩ :=
      fixedWidthMaskedMatch_correct junk ω m keys columns x r hne hcols hwidth hrw hfit
    exact ⟨hhalt, Or.inr hmatch, hheap, hnext, hcoin⟩

theorem fixed_match_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys : List ℕ) (x r : ℕ)
    (hV : L.Valid w) (hproject : ProjectionReady m L x)
    (hrows : WordBundle m 21 (fixedMatchWords keys L.positions r)) (hret : m.regs 31 ≠ .word 0)
    (hcols : Covers keys.toFinset L.positions) (hwidth : L.positions.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w) :
    ∃ out,
      FragmentSequenceTrace junk ω 31 matchStages 55 m out ∧ MatchAnswer keys x (out.regs 0) ∧
      (∀ j, 10 ≤ j → out.regs j = m.regs j) ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin :=
  match_trace_words junk ω m L keys x _ (by simp [fixedMatchWords]) hV hproject hrows hret
    (fun a => fixedMatchWords_correct junk ω a keys L.positions x r hcols hwidth hrw hfit)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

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

namespace DynStrings.Supplement.FusionFields

def shiftBandDigit (right : Bool) (d x : ℕ) : ℕ :=
  if right then x >>> d else x <<< d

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

end DynStrings.Supplement.FusionFields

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

theorem blockSizes_congr {w : ℕ} {a b : Mem w} (h : a.heap = b.heap) :
    blockSizes a = blockSizes b := by
  unfold blockSizes
  rw [h]


theorem SlottedKeyBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) (he : n.heap = m.heap) :
    SlottedKeyBlock n addr slots keys := ⟨by rw [he]; exact h.contents, h.distinct, h.wordFit⟩

theorem SlottedKeyBlock.length_eq {w : ℕ} {m : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) : slots.length = keys.length := by
  obtain ⟨_, _, _, hl⟩ := h.contents
  exact hl.length_eq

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

private theorem loadSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (i p s addr : ℕ) (hw : 0 < w)
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1))) (hptr : m.regs 29 = .ptr addr)
    (hpack : m.regs 33 = .word (BitVec.ofNat w p)) (hwidth : m.regs 34 = .word (BitVec.ofNat w s)) :
    let a := ((m.setReg 8 (.word (BitVec.ofNat w (i + 1)))).setReg 7 (.word 1)).putWords 0 [i, p, s]
    run junk loadSlotWitness ω ⟨0, m, .running⟩ 7 = ⟨6, a.setReg 3 (.ptr addr), .halted⟩ := by
  have hs : BitVec.ofNat w (i + 1) - 1#w = BitVec.ofNat w i := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.succ_pos _), Nat.succ_sub_one]
  simp [run, Function.iterate_succ_apply', step, loadSlotWitness, hrow, hptr, hpack, hwidth,
    Mem.putWords, Mem.setReg, Function.update, BinOp.eval, hs]

attribute [local irreducible] run

theorem readSlotWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (addr : ℕ) (slots keys : List ℕ) (s i : ℕ) (hi : i < keys.length)
    (hs : 0 < s) (hfit : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s)
    (h : SlottedKeyBlock m addr slots keys) (hptr : m.regs 29 = .ptr addr)
    (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1)))
    (hpack : m.regs 33 = .word (BitVec.ofNat w (pack s slots)))
    (hwidth : m.regs 34 = .word (BitVec.ofNat w s)) (hret : m.regs 31 ≠ .word 0) :
    let W := BitVec.ofNat w
    let out := run junk readSlotWitness ω ⟨0, m, .running⟩ 16
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 0 = .word (W keys[i]) ∧ out.mem.regs 8 = .word (W (i + 1)) := by
  intro W out
  have hlen : 1 ≤ slots.length := by rw [h.length_eq]; omega
  have hsw : s ≤ w :=
    (show s ≤ s * slots.length by simpa using Nat.mul_le_mul_left s hlen).trans hfit
  have hw : 0 < w := hs.trans_le hsw
  let load := run junk loadSlotWitness ω ⟨0, m, .running⟩ 7
  let a := (((m.setReg 8 (.word (BitVec.ofNat w (i + 1)))).setReg 7 (.word 1)).putWords 0 [i, pack s slots, s]).setReg 3 (.ptr addr)
  have ha : load = ⟨6, a, .halted⟩ :=
    loadSlotWitness_correct junk ω m i (pack s slots) s addr hw hrow hptr hpack hwidth
  let b := run junk readSlottedKey ω ⟨0, a, .running⟩ 8
  have hc : b.status = .halted ∧ b.mem.heap = a.heap ∧ b.mem.next = a.next ∧ b.mem.coin = a.coin ∧
      b.mem.regs 0 = .word (W keys[i]) := by
    apply readSlottedKey_correct junk ω a addr slots keys s i hi hs hfit hslot
    · exact h.copy (by simp [a, Mem.setReg])
    all_goals simp [a, Mem.setReg, Function.update, Mem.putWords]
  obtain ⟨hb, hbH, hbN, hbC, hbO⟩ := hc
  have hpr : a.regs 31 ≠ .word 0 := by
    simpa [a, Mem.setReg, Function.update, Mem.putWords] using hret
  have hi8 : b.mem.regs 8 = .word (W (i + 1)) := by
    have he := run_preserves_high junk ω (show writesBelow readSlottedKey 7 = true by decide)
      ⟨0, a, .running⟩ 8 8 (by decide)
    change b.mem.regs 8 = a.regs 8 at he
    rw [he]
    simp [a, W, Mem.setReg, Function.update, Mem.putWords]
  obtain ⟨hc₁, hp₁⟩ := checkLinkedFragment_sound (show checkLinkedFragment loadSlotWitness 31 = true by decide)
  obtain ⟨hc₂, hp₂⟩ := checkLinkedFragment_sound (show checkLinkedFragment readSlottedKey 31 = true by decide)
  have tail : FragmentSequenceTrace junk ω 31 [readSlottedKey] 8 load.mem b.mem := by
    rw [ha]
    exact .cons (by decide) hc₂ hp₂ hpr hb (.nil _)
  have trace : FragmentSequenceTrace junk ω 31 slotWitnessStages 15 m b.mem :=
    .cons (by decide) hc₁ hp₁ hret (by change load.status = .halted; rw [ha]) tail
  have hOut : out = ⟨(linkSequence 31 0 slotWitnessStages).length, b.mem, .halted⟩ :=
    trace.halt junk ω 31
  rw [hOut]
  exact ⟨rfl, by simpa [a, Mem.setReg] using hbH, by simpa [a, Mem.setReg] using hbN,
    by simpa [a, Mem.setReg] using hbC, hbO, hi8⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- The mutable row matrices and rank-order slot list describe the same
keys, and the projection descriptor supplies the current column order. -/
structure SlottedLookupReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys slots : List ℕ) (addr r s x : ℕ) : Prop where
  project : ProjectionReady m L x
  rows : WordBundle m 21 (fixedMatchWords keys L.positions r)
  keyPointer : m.regs 29 = .ptr addr
  outerReturn : m.regs 31 ≠ .word 0
  slotWord : m.regs 33 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : m.regs 34 = .word (BitVec.ofNat w s)
  keyBlock : SlottedKeyBlock m addr slots keys

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

private theorem filter_length_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    (keys.filter fun x => decide (x < keys[i])).length = i := by
  induction keys generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    cases i with
    | zero =>
      have hnone : (tail.filter fun x => decide (x < head)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simpa using (Nat.not_lt_of_le (hhead a ha).le)
      simp [hnone]
    | succ i =>
      have hi' : i < tail.length := by simpa using hi
      have hfirst := hhead tail[i] (List.getElem_mem hi')
      have he := ih htail i hi'
      simp [List.getElem_cons_succ, hfirst, he]

/-- A row in strict order has its physical row number as strict rank. -/
theorem strict_rank_at_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    keyRank keys.toFinset keys[i] = i := by
  unfold keyRank
  have hnd : keys.Nodup := h.imp (fun hab => Nat.ne_of_lt hab)
  let p := fun (a : ℕ) => decide (a < keys[i])
  have he : (keys.filter p).toFinset = keys.toFinset.filter (· < keys[i]) := by
    ext a
    simp [p]
  rw [← he, List.toFinset_card_of_nodup (hnd.filter p)]
  exact filter_length_row keys h i hi

/-- Form the second query by taking the extreme bits below the first
mismatch. An exact hit leaves the query unchanged. -/
def secondRankQuery (x first : ℕ) : ℕ :=
  if first < x then setBelow x (branchBit x first) else clearBelow x (branchBit x first)

/-- Two matches determine the strict rank, including exact hits and
queries between or outside the stored keys. -/
theorem strict_rank_from_two_rows (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (x first i : ℕ) (hi : i < keys.length)
    (ha : Matches keys.toFinset x first)
    (hb : Matches keys.toFinset (secondRankQuery x first) keys[i]) :
    keyRank keys.toFinset x = i + if first < x then 1 else 0 := by
  have hiRank := strict_rank_at_row keys h i hi
  rcases Nat.lt_trichotomy first x with hlt | he | hgt
  · have hb' : Matches keys.toFinset (setBelow x (branchBit x first)) keys[i] := by
      simpa only [secondRankQuery, if_pos hlt] using hb
    rw [if_pos hlt, rank_from_predecessor_match ha hlt hb', hiRank]
  · subst first
    have hq : secondRankQuery x x = x := by simp [secondRankQuery, branchBit, clearBelow]
    rw [hq] at hb
    rw [if_neg (Nat.lt_irrefl x), Nat.add_zero, matches_unique ha hb, hiRank]
  · have hn : ¬ first < x := Nat.not_lt_of_ge hgt.le
    have hb' : Matches keys.toFinset (clearBelow x (branchBit x first)) keys[i] := by
      simpa only [secondRankQuery, if_neg hn] using hb
    rw [if_neg hn, Nat.add_zero, rank_from_successor_match ha hgt hb', hiRank]

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem finishRank_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (i delta : ℕ) (hw : 0 < w) (hrow : m.regs 0 = .word (BitVec.ofNat w (i + 1)))
    (hdelta : m.regs 27 = .word (BitVec.ofNat w delta)) :
    let f := run junk finishRank ω ⟨0, m, .running⟩ 4
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (i + delta)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  have hsub : BitVec.ofNat w (i + 1) - 1#w = BitVec.ofNat w i := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.succ_pos _),
      Nat.succ_sub_one]
  simp [run, Function.iterate_succ_apply', step, finishRank, hrow, hdelta, hsub,
    Mem.setReg, Function.update, BinOp.eval, BitVec.ofNat_add_ofNat]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private theorem adjustSlotRankQuery_private (r : ℕ) (hr : 10 ≤ r) (h27 : r ≠ 27) (h28 : r ≠ 28) :
    PrivateRegister adjustSlotRankQuery r := by
  intro ins hi he
  have hm : some r ∈ adjustSlotRankQuery.map Instr.destination := List.mem_map.mpr ⟨ins, hi, he⟩
  simp [adjustSlotRankQuery, Instr.destination] at hm
  omega

attribute [local irreducible] run

set_option maxHeartbeats 1300000 in
private theorem adjustSlotRankQuery_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (x y : ℕ) (hw : 0 < w) (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (hquery : m.regs 28 = .word (BitVec.ofNat w x)) (hkey : m.regs 0 = .word (BitVec.ofNat w y)) :
    let f := run junk adjustSlotRankQuery ω ⟨0, m, .running⟩ 9
    f.status = .halted ∧ f.mem.regs 28 = .word (BitVec.ofNat w (FusionTrie.secondRankQuery x y)) ∧
      f.mem.regs 27 = .word (BitVec.ofNat w (if y < x then 1 else 0)) ∧ f.mem.heap = m.heap ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  let W := BitVec.ofNat w
  let j := FusionTrie.branchBit x y
  have hx1 : (W x).toNat = x := by simp [W, Nat.mod_eq_of_lt hx]
  have hy1 : (W y).toNat = y := by simp [W, Nat.mod_eq_of_lt hy]
  have hxor : x ^^^ y < 2 ^ w := Nat.xor_lt_two_pow hx hy
  have hxorWord : W x ^^^ W y = W (x ^^^ y) := BitVec.ofNat_xor.symm
  have hxorNat : (W (x ^^^ y)).toNat = x ^^^ y := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxor]
  have hj : j < w := by
    dsimp only [j, FusionTrie.branchBit]
    by_cases he : x ^^^ y = 0
    · simpa [he] using hw
    · exact (Nat.log2_lt he).mpr hxor
  have hjw : j < 2 ^ w := hj.trans Nat.lt_two_pow_self
  let flag : BitVec w := if y < x then 1 else 0
  let memo := (((m.setReg 1 (.word 1)).setReg 27 (.word flag))).setReg 6 (.word (W j))
  have hbefore : run junk adjustSlotRankQuery ω ⟨0, m, .running⟩ 4 = ⟨4, memo, .running⟩ := by
    dsimp only [W] at hx1 hy1 hxorWord hxorNat
    simp [run, Function.iterate_succ_apply', step, adjustSlotRankQuery, hquery, hkey, hxorNat,
      hxorWord, hx1, hy1, memo, flag, j, W, FusionTrie.branchBit, Mem.setReg, Function.update,
      BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor]
  have hf : f = run junk adjustSlotRankQuery ω ⟨4, memo, .running⟩ 5 := by
    change run junk adjustSlotRankQuery ω ⟨0, m, .running⟩ 9 = _
    rw [show 9 = 4 + 5 by decide, run_add_steps, hbefore]
  have hsr : W x >>> (W j).toNat = W (x >>> j) := word_shr w x j hx hjw
  have hsl : W (x >>> j) <<< (W j).toNat = W (FusionTrie.clearBelow x j) := word_shl w _ _ hjw
  have hmask : (1#w <<< (W j).toNat) - 1#w = W (2 ^ j - 1) := word_mask w j hw hjw
  have hor : W x ||| W (2 ^ j - 1) = W (FusionTrie.setBelow x j) := BitVec.ofNat_or.symm
  rw [hf]
  by_cases h : y < x
  · dsimp only [W] at hmask hor
    simp [run, Function.iterate_succ_apply', step, adjustSlotRankQuery, hquery, memo, flag,
      h, hw.ne', W, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
      -BitVec.ofNat_pow, hmask, hor, FusionTrie.secondRankQuery, j]
  · dsimp only [W] at hsr hsl
    simp [run, Function.iterate_succ_apply', step, adjustSlotRankQuery, hquery, memo, flag,
      h, W, Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat,
      hsr, hsl, FusionTrie.secondRankQuery, j]

set_option maxHeartbeats 1600000 in
theorem rankSlottedNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys slots : List ℕ) (addr r s x : ℕ)
    (hV : L.Valid w) (hready : SlottedLookupReady m L keys slots addr r s x)
    (hx : x < 2 ^ w) (hne : keys ≠ []) (horder : keys.Pairwise (· < ·))
    (hcols : FusionTrie.Covers keys.toFinset L.positions)
    (hwidth : L.positions.length < r) (hrw : r ≤ w) (hfit : r * keys.length ≤ w)
    (hs : 0 < s) (hfitS : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let f := run junk rankSlottedNode ω ⟨0, m, .running⟩ 140
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (FusionTrie.keyRank keys.toFinset x)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro f
  obtain ⟨a, haTrace, ha, haHi, haM, haN, haC⟩ :=
    fixed_match_trace junk ω m L keys x r hV hready.project hready.rows hready.outerReturn
      hcols hwidth hrw hfit
  obtain ⟨i, hi, hiOut, hiMatch⟩ := ha.resolve_left (fun h => hne h.1)
  let y := keys[i]
  let q := FusionTrie.secondRankQuery x y
  let diff := if y < x then 1 else 0
  have hw : 0 < w := (show 0 < r by omega).trans_le hrw
  have hy : y < 2 ^ w := hready.keyBlock.wordFit _ (List.getElem_mem hi)
  have haRet : a.regs 31 ≠ .word 0 := by rw [haHi _ (by decide)]; exact hready.outerReturn
  let b := run junk readSlotWitness ω ⟨0, a, .running⟩ 16
  obtain ⟨hbH, hbM, hbN, hbC, hbY, _⟩ := readSlotWitness_correct junk ω a
    addr slots keys s i hi hs hfitS hslot (hready.keyBlock.copy haM)
    ((haHi _ (by decide)).trans hready.keyPointer) hiOut
    ((haHi _ (by decide)).trans hready.slotWord) ((haHi _ (by decide)).trans hready.slotWidth) haRet
  have hbHi (j : ℕ) (hj : 10 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow readSlotWitness 10 = true by decide)
      ⟨0, a, .running⟩ 16 j hj).trans (haHi j hj)
  have hbRet : b.mem.regs 31 ≠ .word 0 := by rw [hbHi _ (by decide)]; exact hready.outerReturn
  let c := run junk adjustSlotRankQuery ω ⟨0, b.mem, .running⟩ 9
  obtain ⟨hcH, hcQ, hcDir, hcM, hcN, hcC⟩ :=
    adjustSlotRankQuery_correct junk ω b.mem x y hw hx hy
      ((hbHi _ (by decide)).trans hready.project.input) hbY
  have hcHigh (j : ℕ) (hj : 10 ≤ j) (h27 : j ≠ 27) (h28 : j ≠ 28) :
      c.mem.regs j = m.regs j :=
    (run_private_register junk ω (adjustSlotRankQuery_private j hj h27 h28)
      ⟨0, b.mem, .running⟩ 9).trans (hbHi j hj)
  have hcRet : c.mem.regs 31 ≠ .word 0 := by rw [hcHigh _ (by decide) (by decide) (by decide)]; exact hready.outerReturn
  have hcProj : ProjectionReady c.mem L q := by
    constructor
    · intro j hj
      have hj5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [hcHigh _ (by omega) (by omega) (by omega)]
      exact hready.project.first j hj
    · intro j hj
      have hj6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [hcHigh _ (by omega) (by omega) (by omega)]
      exact hready.project.second j hj
    · rw [hcHigh _ (by decide) (by decide) (by decide)]
      exact hready.project.mask
    · exact hcQ
    · rw [hcHigh _ (by decide) (by decide) (by decide)]
      exact hready.project.ret
  have hcRows : WordBundle c.mem 21 (fixedMatchWords keys L.positions r) := by
    intro j hj
    have hj5 : j < 5 := by simpa [fixedMatchWords] using hj
    rw [hcHigh _ (by omega) (by omega) (by omega)]
    exact hready.rows j hj
  obtain ⟨d, hdTrace, hd, hdHi, hdM, hdN, hdC⟩ :=
    fixed_match_trace junk ω c.mem L keys q r hV hcProj hcRows hcRet hcols hwidth hrw hfit
  obtain ⟨j, hj, hjOut, hjMatch⟩ := hd.resolve_left (fun h => hne h.1)
  have hdir : d.regs 27 = .word (BitVec.ofNat w diff) := (hdHi _ (by decide)).trans hcDir
  have hcalc : FusionTrie.keyRank keys.toFinset x = j + diff :=
    FusionTrie.strict_rank_from_two_rows keys horder x y j hj hiMatch hjMatch
  have hdRet : d.regs 31 ≠ .word 0 := by rw [hdHi _ (by decide)]; exact hcRet
  let e := run junk finishRank ω ⟨0, d, .running⟩ 4
  obtain ⟨heH, heOut, heM, heN, heC⟩ := finishRank_correct junk ω d j diff hw hjOut hdir
  obtain ⟨bclosed, bpriv⟩ := checkLinkedFragment_sound (show checkLinkedFragment readSlotWitness 31 = true by decide)
  obtain ⟨cclosed, cpriv⟩ := checkLinkedFragment_sound (show checkLinkedFragment adjustSlotRankQuery 31 = true by decide)
  obtain ⟨eclosed, epriv⟩ := checkLinkedFragment_sound (show checkLinkedFragment finishRank 31 = true by decide)
  have hbTrace : FragmentSequenceTrace junk ω 31 [readSlotWitness, adjustSlotRankQuery] 25 a c.mem :=
    .cons (by decide) bclosed bpriv haRet hbH (.cons (by decide) cclosed cpriv hbRet hcH (.nil _))
  have heTrace : FragmentSequenceTrace junk ω 31 [finishRank] 4 d e.mem :=
    .cons (by decide) eclosed epriv hdRet heH (.nil _)
  have ht : FragmentSequenceTrace junk ω 31 mutableRankStages 139 m e.mem :=
    haTrace.append (hbTrace.append (hdTrace.append heTrace))
  have hf : f = ⟨(linkSequence 31 0 mutableRankStages).length, e.mem, .halted⟩ := ht.halt junk ω 31
  rw [hf]
  refine ⟨rfl, by rw [hcalc]; exact heOut, heM.trans (hdM.trans (hcM.trans (hbM.trans haM))),
    heN.trans (hdN.trans (hcN.trans (hbN.trans haN))), heC.trans (hdC.trans (hcC.trans (hbC.trans haC)))⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- A later fragment may reuse all query parameters after changing
scratch registers and leaving the key storage intact. -/
theorem SlottedLookupReady.copy {w : ℕ} {m n : Mem w} {L : ProjectionLayout}
    {keys slots : List ℕ} {addr r s x : ℕ}
    (h : SlottedLookupReady m L keys slots addr r s x) (hm : n.heap = m.heap)
    (hr : ∀ j, 10 ≤ j → n.regs j = m.regs j) :
    SlottedLookupReady n L keys slots addr r s x := by
  refine ⟨h.project.copy hr, ?_, ?_, ?_, ?_, ?_, h.keyBlock.copy hm⟩
  · intro i hi
    rw [hr _ (by omega)]
    exact h.rows i hi
  · rw [hr _ (by decide)]; exact h.keyPointer
  · rw [hr _ (by decide)]; exact h.outerReturn
  · rw [hr _ (by decide)]; exact h.slotWord
  · rw [hr _ (by decide)]; exact h.slotWidth

private theorem saveInsertWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveInsertWitness ω ⟨0, m, .running⟩ 4 =
      ⟨3, ((m.setReg 36 (m.regs 28)).setReg 37 (m.regs 0)).setReg 38 (m.regs 8), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveInsertWitness, Mem.setReg, Function.update]

private theorem extractBitWord {w : ℕ} (x p : ℕ) (hx : x < 2 ^ w) (hp : p < 2 ^ w) :
    (BitVec.ofNat w x >>> (BitVec.ofNat w p).toNat) &&& 1#w =
      BitVec.ofNat w (if x.testBit p then 1 else 0) := by
  rw [word_shr w x p hx hp]
  change BitVec.ofNat w (x >>> p) &&& BitVec.ofNat w 1 = _
  rw [← BitVec.ofNat_and]
  congr 1
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases he : x / 2 ^ p % 2 = 1
  · simp [he]
  · have fle := Nat.mod_lt (x / 2 ^ p) (show 0 < 2 by decide)
    simp [he, show x / 2 ^ p % 2 = 0 by omega]

set_option maxHeartbeats 1200000 in
theorem finishInsertNomination_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (x y mask rank i : ℕ) (hw : 0 < w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hm : mask < 2 ^ w)
    (hr : m.regs 0 = .word (BitVec.ofNat w rank)) (hq : m.regs 36 = .word (BitVec.ofNat w x))
    (hf : m.regs 37 = .word (BitVec.ofNat w y)) (hmReg : m.regs 26 = .word (BitVec.ofNat w mask))
    (hi : m.regs 38 = .word (BitVec.ofNat w (i + 1))) :
    let W := BitVec.ofNat w
    let p := branchBit x y
    let f := run junk finishInsertNomination ω ⟨0, m, .running⟩ 12
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 35 = .word (W p) ∧ f.mem.regs 36 = .word (W x) ∧ f.mem.regs 37 = .word (W y) ∧
      f.mem.regs 38 = .word (W i) ∧ f.mem.regs 39 = .word (W rank) ∧
      f.mem.regs 5 = .word (W (if x.testBit p then 1 else 0)) ∧
      f.mem.regs 6 = .word (W (if y.testBit p then 1 else 0)) ∧
      f.mem.regs 7 = .word (W (if mask.testBit p then 1 else 0)) := by
  intro W p f
  have hxor := Nat.xor_lt_two_pow hx hy
  have hxorWord : W x ^^^ W y = W (x ^^^ y) := BitVec.ofNat_xor.symm
  have hxorNat : (W (x ^^^ y)).toNat = x ^^^ y := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxor]
  have hp : p < w := by
    dsimp only [p, branchBit]
    by_cases he : x ^^^ y = 0
    · simpa [he] using hw
    · exact (Nat.log2_lt he).mpr hxor
  have hpw := hp.trans Nat.lt_two_pow_self
  have hxbit := extractBitWord (w := w) x p hx hpw
  have hybit := extractBitWord (w := w) y p hy hpw
  have hmbit := extractBitWord (w := w) mask p hm hpw
  have hsub : W (i + 1) - 1#w = W i := by
    dsimp only [W]
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') (Nat.succ_pos _), Nat.succ_sub_one]
  dsimp only [W] at hsub hxorWord hxorNat
  simp [f, W, run, Function.iterate_succ_apply', step, finishInsertNomination, Mem.setReg,
    Function.update, BinOp.eval, hr, hq, hf, hmReg, hi, hsub, hxorWord, hxorNat,
    -BitVec.toNat_ofNat, -BitVec.ofNat_xor]
  exact ⟨rfl, hxbit, hybit, hmbit⟩

attribute [local irreducible] run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem nominateFusionInsertion_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys slots : List ℕ) (addr r s x : ℕ)
    (hV : L.Valid w) (hready : SlottedLookupReady m L keys slots addr r s x)
    (hx : x < 2 ^ w) (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·))
    (hcols : Covers keys.toFinset L.positions) (hwidth : L.positions.length < r)
    (hrw : r ≤ w) (hfit : r * keys.length ≤ w)
    (hs : 0 < s) (hfitS : s * slots.length ≤ w) (hslot : ∀ slot ∈ slots, slot < 2 ^ s) :
    let W := BitVec.ofNat w
    let out := run junk nominateFusionInsertion ω ⟨0, m, .running⟩ 228
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      ∃ (i : ℕ) (hi : i < keys.length), Matches keys.toFinset x keys[i] ∧
        let p := branchBit x keys[i]
        out.mem.regs 35 = .word (W p) ∧ out.mem.regs 36 = .word (W x) ∧
        out.mem.regs 37 = .word (W keys[i]) ∧ out.mem.regs 38 = .word (W i) ∧
        out.mem.regs 39 = .word (W (keyRank keys.toFinset x)) ∧
        out.mem.regs 5 = .word (W (if x.testBit p then 1 else 0)) ∧
        out.mem.regs 6 = .word (W (if keys[i].testBit p then 1 else 0)) ∧
        out.mem.regs 7 = .word (W (if L.mask.testBit p then 1 else 0)) := by
  intro W out
  obtain ⟨a, atr, amatch, aKeep, aHeap, aNext, aCoin⟩ := fixed_match_trace junk ω m L keys x r hV
    hready.project hready.rows hready.outerReturn hcols hwidth hrw hfit
  obtain ⟨i, hi, hiOut, hiMatch⟩ := amatch.resolve_left (fun h => hne h.1)
  let y := keys[i]
  have aready := hready.copy aHeap aKeep
  let b := run junk readSlotWitness ω ⟨0, a, .running⟩ 16
  obtain ⟨bHalt, bHeap, bNext, bCoin, bKey, bIndex⟩ :=
    readSlotWitness_correct junk ω a addr slots keys s i hi hs hfitS hslot aready.keyBlock
      aready.keyPointer hiOut aready.slotWord aready.slotWidth aready.outerReturn
  have bKeep (j : ℕ) (hj : 10 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow readSlotWitness 10 = true by decide)
      ⟨0, a, .running⟩ 16 j hj).trans (aKeep j hj)
  have bQuery : b.mem.regs 28 = .word (W x) := (bKeep _ (by decide)).trans hready.project.input
  let c := run junk saveInsertWitness ω ⟨0, b.mem, .running⟩ 4
  have hc : c = ⟨3, ((b.mem.setReg 36 (b.mem.regs 28)).setReg 37 (b.mem.regs 0)).setReg
      38 (b.mem.regs 8), .halted⟩ := saveInsertWitness_correct junk ω b.mem
  have cHeap : c.mem.heap = b.mem.heap := by rw [hc]; rfl
  have cNext : c.mem.next = b.mem.next := by rw [hc]; rfl
  have cCoin : c.mem.coin = b.mem.coin := by rw [hc]; rfl
  have cSame (j : ℕ) (h0 : j ≠ 36) (h1 : j ≠ 37) (h2 : j ≠ 38) :
      c.mem.regs j = b.mem.regs j := by
    rw [hc]
    simp [Mem.setReg, Function.update, h0, h1, h2]
  have cReady : SlottedLookupReady c.mem L keys slots addr r s x := by
    have cKeep (j : ℕ) (hl : 10 ≤ j) (hu : j < 36) : c.mem.regs j = m.regs j :=
      (cSame j (by omega) (by omega) (by omega)).trans (bKeep j hl)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hready.keyBlock.copy (cHeap.trans (bHeap.trans aHeap))⟩
    · intro j hj
      have h5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [cKeep _ (by omega) (by omega)]
      exact hready.project.first j hj
    · intro j hj
      have h6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [cKeep _ (by omega) (by omega)]
      exact hready.project.second j hj
    · rw [cKeep _ (by decide) (by decide)]; exact hready.project.mask
    · rw [cKeep _ (by decide) (by decide)]; exact hready.project.input
    · rw [cKeep _ (by decide) (by decide)]; exact hready.project.ret
    · intro j hj
      have h5 : j < 5 := by simpa [fixedMatchWords] using hj
      rw [cKeep _ (by omega) (by omega)]
      exact hready.rows j hj
    · rw [cKeep _ (by decide) (by decide)]; exact hready.keyPointer
    · rw [cKeep _ (by decide) (by decide)]; exact hready.outerReturn
    · rw [cKeep _ (by decide) (by decide)]; exact hready.slotWord
    · rw [cKeep _ (by decide) (by decide)]; exact hready.slotWidth
  let d := run junk rankSlottedNode ω ⟨0, c.mem, .running⟩ 140
  obtain ⟨dHalt, dRank, dHeap, dNext, dCoin⟩ := rankSlottedNode_correct junk ω c.mem
    L keys slots addr r s x hV cReady hx hne hsort hcols hwidth hrw hfit hs hfitS hslot
  have dKeep (j : ℕ) (hj : 30 ≤ j) : d.mem.regs j = c.mem.regs j :=
    run_preserves_high junk ω (show writesBelow rankSlottedNode 30 = true by decide)
      ⟨0, c.mem, .running⟩ 140 j hj
  have dX : d.mem.regs 36 = .word (W x) := by
    rw [dKeep _ (by decide), hc]
    simpa [Mem.setReg, Function.update] using bQuery
  have dY : d.mem.regs 37 = .word (W y) := by
    rw [dKeep _ (by decide), hc]
    simpa [Mem.setReg, Function.update] using bKey
  have dI : d.mem.regs 38 = .word (W (i + 1)) := by
    rw [dKeep _ (by decide), hc]
    simpa [Mem.setReg, Function.update] using bIndex
  have dM : d.mem.regs 26 = .word (W L.mask) := by
    have hd := run_private_register junk ω
      (checkLinkedFragment_sound (show checkLinkedFragment rankSlottedNode 26 = true by decide)).2
      ⟨0, c.mem, .running⟩ 140
    change d.mem.regs 26 = c.mem.regs 26 at hd
    rw [hd]
    exact cReady.project.mask
  let e := run junk finishInsertNomination ω ⟨0, d.mem, .running⟩ 12
  have hw : 0 < w := (show 0 < r by omega).trans_le hrw
  have hm : L.mask < 2 ^ w := hV.mask_fit.trans_le (Nat.pow_le_pow_right (by decide) hV.input_fit)
  obtain ⟨eHalt, eHeap, eNext, eCoin, eP, eX, eY, eI, eRank, eB, eW, eM⟩ :=
    finishInsertNomination_correct junk ω d.mem x y L.mask (keyRank keys.toFinset x) i hw hx
      (hready.keyBlock.wordFit _ (List.getElem_mem hi)) hm dRank dX dY dM dI
  have aRet : a.regs 31 ≠ .word 0 := aready.outerReturn
  have bRet : b.mem.regs 31 ≠ .word 0 := by rw [bKeep _ (by decide)]; exact hready.outerReturn
  have cRet : c.mem.regs 31 ≠ .word 0 := cReady.outerReturn
  have dRet : d.mem.regs 31 ≠ .word 0 := by rw [dKeep _ (by decide)]; exact cRet
  have tail : FragmentSequenceTrace junk ω 31
      [readSlotWitness, saveInsertWitness, rankSlottedNode, finishInsertNomination] 172 a e.mem :=
    .consChecked (by decide) (by decide) aRet bHalt
      (.consChecked (by decide) (by decide) bRet (by change c.status = .halted; rw [hc])
        (.consChecked (by decide) (by decide) cRet dHalt
          (.consChecked (by decide) (by decide) dRet eHalt (.nil _))))
  have tr : FragmentSequenceTrace junk ω 31 insertionNominationStages 227 m e.mem := atr.append tail
  have hout : out = ⟨(linkSequence 31 0 insertionNominationStages).length, e.mem, .halted⟩ :=
    tr.halt junk ω 31
  rw [hout]
  exact ⟨rfl, eHeap.trans (dHeap.trans (cHeap.trans (bHeap.trans aHeap))),
    eNext.trans (dNext.trans (cNext.trans (bNext.trans aNext))),
    eCoin.trans (dCoin.trans (cCoin.trans (bCoin.trans aCoin))),
    i, hi, hiMatch, eP, eX, eY, eI, eRank, eB, eW, eM⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

theorem reversedPairIndex_lt {pairs i : ℕ} (hi : i < 2 * pairs) :
    reversedPairIndex pairs i < 2 * pairs := by
  unfold reversedPairIndex
  omega

theorem reversedPairIndex_twice {pairs i : ℕ} (hi : i < 2 * pairs) :
    reversedPairIndex pairs (reversedPairIndex pairs i) = i := by
  unfold reversedPairIndex
  omega

/-- Read the interleaved multiplication word as a list of single
blocks, in physical field order. -/
theorem pairedBlocks_reverse (b n : ℕ) (weight : ℕ → ℕ) :
    pairedBlocks b n (fun i => weight (2 * (n - 1 - i)))
      (fun i => weight (2 * (n - 1 - i) + 1)) =
    pack b ((List.range (2 * n)).map fun j => weight (reversedPairIndex n j)) := by
  rw [pairedBlocks, pack_range, pack_range, ← sum_pairs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : reversedPairIndex n (2 * i) = 2 * (n - 1 - i) := by
    unfold reversedPairIndex
    omega
  have ho : reversedPairIndex n (2 * i + 1) = 2 * (n - 1 - i) + 1 := by
    unfold reversedPairIndex
    omega
  rw [he, ho, show b * (2 * i) = 2 * b * i by ring,
    show b * (2 * i + 1) = 2 * b * i + b by ring, pow_add]
  ring

theorem ProjectionLayout.firstWord_eq_shiftWord (L : ProjectionLayout) :
    L.firstWords.head? = some (shiftWord L.blockWidth L.pairs (fun i => 2 ^ L.shift i)) := by
  simp only [ProjectionLayout.firstWords, List.head?_cons, Option.some.injEq, shiftWord, shiftFields]
  exact pairedBlocks_reverse L.blockWidth L.pairs (fun i => 2 ^ L.shift i)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def outsidePack (b n mask skip : ℕ) (shift : ℕ → ℕ) : ℕ :=
  ∑ j ∈ (Finset.range n).erase skip, blockBits b mask j <<< shift j

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

def outsideShiftWord (L : ProjectionLayout) (skip : ℕ) : ℕ :=
  shiftWord L.blockWidth L.pairs (Function.update (fun i => 2 ^ L.shift i) skip 0)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem word_udiv {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x / BitVec.ofNat w y = BitVec.ofNat w (x / y) := by
  have hr := (Nat.div_le_self x y).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hr]

theorem word_umod {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    BitVec.ofNat w x % BitVec.ofNat w y = BitVec.ofNat w (x % y) := by
  have hr := (Nat.mod_le x y).trans_lt hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hr]

set_option maxHeartbeats 1250000 in
theorem prepareProjectionRepair_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p : ℕ)
    (h : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs)
    (hm : m.regs 20 = .word (BitVec.ofNat w L.mask))
    (hb : m.regs 22 = .word (BitVec.ofNat w L.blockWidth))
    (hn : m.regs 23 = .word (BitVec.ofNat w L.pairs))
    (hpreg : m.regs 24 = .word (BitVec.ofNat w p)) :
    let W := BitVec.ofNat w
    let b := L.blockWidth
    let j := p / b
    let mask := L.mask ||| 2 ^ p
    let out := run junk prepareProjectionRepair ω ⟨0, m, .running⟩ 18
    out.status = .halted ∧ out.mem.regs 14 = .word (W j) ∧
      out.mem.regs 15 = .word (W (b * reversedPairIndex L.pairs j)) ∧
      out.mem.regs 16 = .word (W mask) ∧ out.mem.regs 17 = .word (W (blockBits b mask j)) ∧
      out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro W b j mask out
  let n := L.pairs
  let span := b * (2 * n)
  have hspan : span ≤ w := by
    change b * (2 * n) ≤ w
    rw [show b * (2 * n) = 2 * b * n by ring]
    exact h.input_fit
  have hp_span : p < span := by
    change p < b * (2 * n)
    rw [Nat.mul_comm b]
    exact (Nat.div_lt_iff_lt_mul h.block_pos).mp hp
  have hn_span : 2 * n ≤ span := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 * n) h.block_pos
  have hb_span : b ≤ span := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left b (show 1 ≤ 2 * n from by have := h.pairs_pos; omega)
  have h2w : 2 ≤ w := (show 2 ≤ 2 * n by have := h.pairs_pos; omega).trans (hn_span.trans hspan)
  have hw : 0 < w := by omega
  have hwb : b < 2 ^ w := (hb_span.trans hspan).trans_lt Nat.lt_two_pow_self
  have hwn : n < 2 ^ w := ((Nat.le_mul_of_pos_left n (by decide : 0 < 2)).trans
    (hn_span.trans hspan)).trans_lt Nat.lt_two_pow_self
  have hwp : p < 2 ^ w := (hp_span.trans_le hspan).trans Nat.lt_two_pow_self
  have hwj : j < 2 ^ w := ((show j < 2 * n from hp).trans_le
    (hn_span.trans hspan)).trans Nat.lt_two_pow_self
  have hw2 : 2 < 2 ^ w := h2w.trans_lt Nat.lt_two_pow_self
  have ho : b * j < 2 ^ w := by
    have he : b * j ≤ span := Nat.mul_le_mul_left _ hp.le
    exact (he.trans hspan).trans_lt Nat.lt_two_pow_self
  have hrawmask : mask < 2 ^ w := by
    apply Nat.or_lt_two_pow
    · exact h.mask_fit.trans_le (Nat.pow_le_pow_right (by decide) h.input_fit)
    · exact Nat.pow_lt_pow_right (by decide) (hp_span.trans_le hspan)
  have hq : W p / W b = W j := word_udiv hwp hwb
  have hq2 : W j / (2#w) = W (j / 2) := word_udiv hwj hw2
  have hr2 : W j % (2#w) = W (j % 2) := word_umod hwj hw2
  have hsub : W n - (1#w) = W (n - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') h.pairs_pos
  have hsub2 : W (n - 1) - W (j / 2) = W (n - 1 - j / 2) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ ((Nat.div_le_self _ _).trans_lt hwj) (by
      have hjn : j < 2 * n := hp
      apply Nat.le_sub_one_of_lt
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      rwa [Nat.mul_comm])
  have hm2 : W (n - 1 - j / 2) * (2#w) = W (2 * (n - 1 - j / 2)) := by
    change BitVec.ofNat w (n - 1 - j / 2) * BitVec.ofNat w 2 = _
    rw [BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  have hidx : W (2 * (n - 1 - j / 2)) + W (j % 2) = W (reversedPairIndex n j) :=
    (BitVec.ofNat_add _ _).symm
  have hm_ofs : W b * W (reversedPairIndex n j) = W (b * reversedPairIndex n j) :=
    BitVec.ofNat_mul_ofNat _ _
  have hp_bit : (1#w) <<< (W p).toNat = W (2 ^ p) := by
    change BitVec.ofNat w 1 <<< (BitVec.ofNat w p).toNat = _
    rw [word_shl w 1 p hwp, Nat.shiftLeft_eq, Nat.one_mul]
  have hmask_word : W L.mask ||| W (2 ^ p) = W mask := BitVec.ofNat_or.symm
  have hm_raw : W b * W j = W (b * j) := BitVec.ofNat_mul_ofNat _ _
  have hraw : W mask >>> (W (b * j)).toNat = W (mask >>> (b * j)) := word_shr w _ _ hrawmask ho
  have hband : (1#w <<< (W b).toNat) - 1#w = W (2 ^ b - 1) := word_mask w b hw hwb
  have hlocal : W (mask >>> (b * j)) &&& W (2 ^ b - 1) = W (blockBits b mask j) :=
    BitVec.ofNat_and.symm
  have hb' : m.regs 22 = .word (W b) := hb
  have hn' : m.regs 23 = .word (W n) := hn
  dsimp only [W] at hq hq2 hr2 hsub hsub2 hm2 hidx hm_ofs hp_bit hmask_word hm_raw hraw hband hlocal hb' hn'
  simp [out, run, Function.iterate_succ_apply', step, prepareProjectionRepair, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.ofNat_pow, -BitVec.toNat_ofNat, -BitVec.ofNat_or,
    hm, hb', hn', hpreg, hq, hq2, hr2, hsub, hsub2, hm2, hidx, hm_ofs, hp_bit,
    hmask_word, hm_raw, hraw, hband, hlocal, W] <;> rfl

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Build the repeated low-bit word from its geometric-sum formula. The
formula also covers zero rows. -/
theorem repeat_word_division (width count : ℕ) (hw : 0 < width) :
    (2 ^ (width * count) - 1) / (2 ^ width - 1) = ones width count := by
  have hd : 2 ^ width - 1 + 1 = 2 ^ width := Nat.sub_add_cancel (Nat.two_pow_pos width)
  have hprod : 2 ^ (width * count) = (2 ^ width - 1) * ones width count + 1 := by
    induction count with
    | zero => simp [ones, pack]
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, ih]
      change ((2 ^ width - 1) * ones width k + 1) * 2 ^ width =
        (2 ^ width - 1) * (2 ^ width * ones width k + 1) + 1
      have hbase : ((2 ^ width - 1) + 1) * 2 ^ width = 2 ^ width * 2 ^ width :=
        congrArg (· * 2 ^ width) hd
      nlinarith only [hd, hbase]
  have hpos : 0 < 2 ^ width - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hw.ne')
  rw [hprod, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hpos]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

open scoped BigOperators

theorem ones_range (width count : ℕ) :
    ones width count = ∑ i ∈ Finset.range count, 2 ^ (width * i) := by
  have hrepl : List.replicate count 1 = (List.range count).map (fun _ => (1 : ℕ)) := by
    simp
  unfold ones
  rw [hrepl, pack_range]
  simp

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionRepairReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {p r n : ℕ}
    (h : ProjectionRepairReady a L p r n) (he : ∀ i, 20 ≤ i → b.regs i = a.regs i) :
    ProjectionRepairReady b L p r n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.weights
  · rw [he _ (by decide)]; exact h.blockWidth
  · rw [he _ (by decide)]; exact h.pairs
  · rw [he _ (by decide)]; exact h.newBit
  · rw [he _ (by decide)]; exact h.evenMask
  · rw [he _ (by decide)]; exact h.productOffset
  · rw [he _ (by decide)]; exact h.productMask
  · rw [he _ (by decide)]; exact h.selectorWidth
  · rw [he _ (by decide)]; exact h.selectorRepeat
  · rw [he _ (by decide)]; exact h.selectorGuard
  · rw [he _ (by decide)]; exact h.selectorWeights
  · rw [he _ (by decide)]; exact h.ret

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- Changing one block's shift and setting one significance bit
preserves validity for the old selected positions. -/
theorem ProjectionLayout.Valid.reset {w : ℕ} {L : ProjectionLayout} (h : L.Valid w)
    (p s : ℕ) (hp : p / L.blockWidth < 2 * L.pairs) (hs : s ≤ L.maxShift)
    (hdis : (↑(Finset.range (2 * L.pairs)) : Set ℕ).PairwiseDisjoint
      (fun i => bitSupport (blockBits L.blockWidth (L.mask ||| 2 ^ p) i <<<
        Function.update L.shift (p / L.blockWidth) s i))) :
    (L.reset p s).Valid w := by
  refine ⟨h.block_pos, h.pairs_pos, h.input_fit, ?_, ?_, h.maxShift_lt, h.carry_bound, ?_,
    hdis, h.packed_fit, h.offset_lt, h.scatter_fit, h.flags_fit, h.width_fit, h.count_fit⟩
  · have hp' : p < 2 * L.blockWidth * L.pairs := by
      have hh := (Nat.div_lt_iff_lt_mul h.block_pos).mp hp
      convert hh using 1 <;> ring
    exact Nat.or_lt_two_pow h.mask_fit (Nat.pow_lt_pow_right (by decide) hp')
  · intro i hi
    change Function.update L.shift (p / L.blockWidth) s i ≤ L.maxShift
    by_cases he : i = p / L.blockWidth
    · subst i
      simpa only [Function.update_self] using hs
    · simpa only [Function.update_of_ne he] using h.shifts_fit i hi
  · intro q hq
    obtain ⟨hl, hbit⟩ := h.support q hq
    refine ⟨hl, ?_⟩
    change (L.mask ||| 2 ^ p).testBit q = true
    simp [Nat.testBit_or, hbit]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- The reordering multiplier of one selected bit. Its exponent is
the distance from its packed position to the extraction position. -/
def reorderFactor (b offset : ℕ) (shift : ℕ → ℕ) (p : ℕ) : ℕ :=
  2 ^ (offset - (p % b + shift (p / b)))

theorem reorderFactor_update_other (b offset p block value : ℕ)
    (shift : ℕ → ℕ) (hother : p / b ≠ block) :
    reorderFactor b offset (Function.update shift block value) p =
      reorderFactor b offset shift p := by
  simp [reorderFactor, Function.update_of_ne hother]

/-- All retained projection factors from the updated block move by a
single common shift. A larger packing shift means a smaller multiplier. -/
theorem reorderFactor_update (b offset p oldValue newValue : ℕ) (shift : ℕ → ℕ)
    (hOld : shift (p / b) = oldValue)
    (hfitOld : p % b + oldValue ≤ offset) (hfitNew : p % b + newValue ≤ offset) :
    (if oldValue ≤ newValue then
      reorderFactor b offset shift p >>> (newValue - oldValue)
    else reorderFactor b offset shift p <<< (oldValue - newValue)) =
      reorderFactor b offset (Function.update shift (p / b) newValue) p := by
  simp only [reorderFactor, hOld, Function.update_self]
  by_cases h : oldValue ≤ newValue
  · rw [if_pos h, Nat.shiftRight_eq_div_pow]
    have he : offset - (p % b + oldValue) =
        (offset - (p % b + newValue)) + (newValue - oldValue) := by omega
    rw [he, pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · rw [if_neg h, Nat.shiftLeft_eq, ← pow_add]
    congr 1
    omega

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

def reorderFields (L : ProjectionLayout) : List ℕ :=
  L.positions.map (reorderFactor L.blockWidth L.bitOffset L.shift)

theorem ProjectionLayout.reorderHead_eq (L : ProjectionLayout) :
    L.secondWords.head? = some (pack L.flagsWidth (reorderFields L)) := by
  simp only [ProjectionLayout.secondWords, ProjectionLayout.moved, reorderFields,
    List.map_map, Function.comp_def, List.head?_cons]
  rfl

theorem reorderFactor_fit {w : ℕ} {L : ProjectionLayout} (h : L.Valid w) (p : ℕ) :
    reorderFactor L.blockWidth L.bitOffset L.shift p < 2 ^ L.flagsWidth :=
  Nat.pow_lt_pow_right (by decide) ((Nat.sub_le _ _).trans_lt h.offset_lt)

theorem reorderFactor_offset_fit {w : ℕ} {L : ProjectionLayout} (h : L.Valid w)
    (p : ℕ) (hp : p / L.blockWidth < 2 * L.pairs) :
    p % L.blockWidth + L.shift (p / L.blockWidth) ≤ L.bitOffset := by
  have hl := (Nat.mod_lt p h.block_pos).le
  have hr := h.shifts_fit _ hp
  exact (Nat.add_le_add hl hr).trans h.packed_fit

set_option maxHeartbeats 1600000 in
/-- The stored reordering multipliers of the retained positions can be
updated as a single packed interval once the new block shift is known. -/
theorem shiftProjectionFactors_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p s : ℕ) (lo band hi : List ℕ)
    (hV : L.Valid w) (hS : (L.reset p s).Valid w)
    (hp : p / L.blockWidth < 2 * L.pairs)
    (hparts : L.positions = lo ++ band ++ hi)
    (hin : ∀ q ∈ band, q / L.blockWidth = p / L.blockWidth)
    (hout : ∀ q ∈ lo ++ hi, q / L.blockWidth ≠ p / L.blockWidth) :
    let W := BitVec.ofNat w
    let j := p / L.blockWidth
    let right := decide (L.shift j ≤ s)
    let d := if right then s - L.shift j else L.shift j - s
    let start := m.putWords 0 [pack L.flagsWidth (reorderFields L), L.flagsWidth * lo.length,
      L.flagsWidth * band.length, d]
    let f := run junk (shiftPackedBand right) ω ⟨0, start, .running⟩ 9
    f.status = .halted ∧
      f.mem.regs 0 = .word (W (pack L.flagsWidth (reorderFields (L.reset p s)))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W j right d start f
  let b := L.blockWidth
  let r := L.flagsWidth
  let L' := L.reset p s
  let f0 := reorderFactor b L.bitOffset L.shift
  let f1 := reorderFactor b L.bitOffset L'.shift
  have hfit0 (q : ℕ) : f0 q < 2 ^ r := reorderFactor_fit hV q
  have hfit1 (q : ℕ) : f1 q < 2 ^ r := reorderFactor_fit hS q
  have he (q : ℕ) (hq : q ∈ lo ++ hi) : f0 q = f1 q :=
    (reorderFactor_update_other b L.bitOffset q j s L.shift (hout q hq)).symm
  have hmap (xs : List ℕ) : (∀ q ∈ xs, f0 q = f1 q) → xs.map f0 = xs.map f1 :=
    List.map_congr_left
  have hlo : lo.map f0 = lo.map f1 := hmap lo (fun q hq => he q (List.mem_append_left _ hq))
  have hhi : hi.map f0 = hi.map f1 := hmap hi (fun q hq => he q (List.mem_append_right _ hq))
  have hcap (q : ℕ) (hq : q ∈ band) : q / b < 2 * L.pairs := (hin q hq).symm ▸ hp
  have hon (q : ℕ) (hq : q ∈ band) :
      shiftBandDigit right d (f0 q) = f1 q := by
    have hloc : q / b = j := hin q hq
    have hOld : L.shift (q / b) = L.shift j := congrArg L.shift hloc
    have hBefore : q % b + L.shift j ≤ L.bitOffset := by
      have t := reorderFactor_offset_fit hV q (hcap q hq)
      change q % b + L.shift (q / b) ≤ L.bitOffset at t
      rwa [hOld] at t
    have hAfter : q % b + s ≤ L.bitOffset := by
      have hp' : q / L'.blockWidth < 2 * L'.pairs := hcap q hq
      have t := reorderFactor_offset_fit hS q hp'
      change q % b + Function.update L.shift j s (q / b) ≤ L.bitOffset at t
      simpa only [hloc, Function.update_self] using t
    have hEq := reorderFactor_update b L.bitOffset q (L.shift j) s L.shift hOld hBefore hAfter
    change (if L.shift j ≤ s then f0 q >>> (s - L.shift j) else f0 q <<< (L.shift j - s)) = _ at hEq
    have hEq' : (if L.shift j ≤ s then f0 q >>> (s - L.shift j) else f0 q <<< (L.shift j - s)) =
        f1 q := by
      rw [hloc] at hEq
      simpa only [f1, L', ProjectionLayout.reset, show p / L.blockWidth = j from rfl] using hEq
    by_cases hle : L.shift j ≤ s
    · simpa [shiftBandDigit, d, right, hle] using hEq'
    · simpa [shiftBandDigit, d, right, hle] using hEq'
  have hmid :
      (band.map f0).map (shiftBandDigit right d) = band.map f1 := by
    rw [List.map_map]
    apply List.map_congr_left
    exact hon
  have hdiv (hr : right = true) :
      ∀ v ∈ band.map f0, 2 ^ d ∣ v := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    have hle : L.shift j ≤ s := of_decide_eq_true hr
    have hloc : q / b = j := hin q hq
    have hc : q % b + s ≤ L.bitOffset := by
      have hp' : q / L'.blockWidth < 2 * L'.pairs := hcap q hq
      have t := reorderFactor_offset_fit hS q hp'
      change q % b + Function.update L.shift j s (q / b) ≤ L.bitOffset at t
      simpa only [hloc, Function.update_self] using t
    have hexp : s - L.shift j ≤ L.bitOffset - (q % b + L.shift j) := by omega
    simpa only [f0, reorderFactor, hloc, d, right, decide_eq_true hle, ↓reduceIte] using
      (pow_dvd_pow (2 : ℕ) hexp)
  have hwidth : 0 < r := (Nat.zero_le L.bitOffset).trans_lt hV.offset_lt
  have hs0 : L.shift j ≤ L.maxShift := hV.shifts_fit _ hp
  have hs1 : s ≤ L.maxShift := by
    have h := hS.shifts_fit j hp
    change Function.update L.shift j s j ≤ L.maxShift at h
    simpa only [Function.update_self] using h
  have hshift : d < 2 ^ w := by
    have hmax : L.maxShift < w := hV.maxShift_lt.trans_le
      ((Nat.le_add_right b L.maxShift).trans (hV.packed_fit.trans (hV.offset_lt.le.trans hV.flags_fit)))
    have hδ : d ≤ L.maxShift := by
      dsimp only [d]
      split
      · exact (Nat.sub_le _ _).trans hs1
      · exact (Nat.sub_le _ _).trans hs0
    exact (hδ.trans_lt hmax).trans Nat.lt_two_pow_self
  have hfit : r * (lo.map f0 ++ band.map f0 ++ hi.map f0).length ≤ w := by
    simpa only [hparts, List.length_append, List.length_map, r] using hV.width_fit
  have hA (xs : List ℕ) : ∀ v ∈ xs.map f0, v < 2 ^ r := by
    intro v hv
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
    exact hfit0 q
  have hM : ∀ v ∈ band.map f0, shiftBandDigit right d v < 2 ^ r := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    rw [hon q hq]
    exact hfit1 q
  have hrun := shiftPackedBand_correct junk ω m r d right (lo.map f0) (band.map f0) (hi.map f0)
    hwidth (hwidth.trans_le hV.flags_fit) hshift hfit (hA lo) (hA band) (hA hi) hM hdiv
  have hinWord : lo.map f0 ++ band.map f0 ++ hi.map f0 = reorderFields L := by
    simp only [reorderFields, hparts, List.map_append, f0, b]
  have houtWord : lo.map f0 ++ (band.map f0).map (shiftBandDigit right d) ++ hi.map f0 =
      reorderFields L' := by
    rw [hlo, hmid, hhi]
    change _ = L.positions.map f1
    rw [hparts, List.map_append, List.map_append]
  dsimp only at hrun
  rw [hinWord, houtWord] at hrun
  simpa only [List.length_map] using hrun

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

def positionsBeforeBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (p / b < j)

def positionsInBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (p / b = j)

def positionsAfterBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (j < p / b)

/-- In raw bit order, the selected block lies between two contiguous
parts. All of its multipliers can therefore shift together. -/
theorem sorted_block_slice (b j : ℕ) (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    positionsBeforeBlock b j xs ++ positionsInBlock b j xs ++ positionsAfterBlock b j xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have ih := ih htail
    have hle (p : ℕ) (hp : p ∈ xs) : x / b ≤ p / b := Nat.div_le_div_right (hhead p hp)
    rcases lt_trichotomy (x / b) j with hsmall | heq | hlarge
    · have hn : ¬ j < x / b := Nat.not_lt_of_ge hsmall.le
      simp only [positionsBeforeBlock, positionsInBlock, positionsAfterBlock, List.filter_cons,
        decide_eq_true hsmall, ↓reduceIte, decide_eq_false (Nat.ne_of_lt hsmall),
        decide_eq_false hn, Bool.false_eq_true, List.cons_append] at ih ⊢
      exact congrArg (x :: ·) ih
    · have hlo : positionsBeforeBlock b j xs = [] := by
        rw [positionsBeforeBlock, List.filter_eq_nil_iff]
        intro p hp
        simpa only [decide_eq_true_eq] using (Nat.not_lt_of_ge (heq ▸ hle p hp))
      have hn : ¬ j < x / b := by rw [heq]; exact lt_irrefl _
      simp only [positionsBeforeBlock, positionsInBlock, positionsAfterBlock, List.filter_cons,
        decide_eq_false (show ¬ x / b < j from by rw [heq]; exact lt_irrefl _),
        decide_eq_true heq, decide_eq_false hn, ↓reduceIte, Bool.false_eq_true] at ⊢
      change positionsBeforeBlock b j xs ++ (x :: positionsInBlock b j xs) ++
        positionsAfterBlock b j xs = x :: xs
      simpa only [hlo, List.nil_append, List.cons_append] using congrArg (x :: ·) ih
    · have hlo : positionsBeforeBlock b j xs = [] := by
        rw [positionsBeforeBlock, List.filter_eq_nil_iff]
        intro p hp
        simpa only [decide_eq_true_eq] using (not_lt_of_ge (hlarge.le.trans (hle p hp)))
      have hmid : positionsInBlock b j xs = [] := by
        rw [positionsInBlock, List.filter_eq_nil_iff]
        intro p hp
        simpa only [decide_eq_true_eq] using (Nat.ne_of_gt (hlarge.trans_le (hle p hp)))
      simp only [positionsBeforeBlock, positionsInBlock, positionsAfterBlock, List.filter_cons,
        decide_eq_false (Nat.not_lt_of_ge hlarge.le), decide_eq_false (Nat.ne_of_gt hlarge),
        decide_eq_true hlarge, ↓reduceIte, Bool.false_eq_true] at ⊢
      change positionsBeforeBlock b j xs ++ positionsInBlock b j xs ++
        (x :: positionsAfterBlock b j xs) = x :: xs
      simpa only [hlo, hmid, List.nil_append] using congrArg (x :: ·) ih

theorem positionsBeforeBlock_eq (b j : ℕ) (xs : List ℕ) (hb : 0 < b) :
    positionsBeforeBlock b j xs = xs.filter (fun p => decide (p < b * j)) := by
  unfold positionsBeforeBlock
  apply List.filter_congr
  intro p hp
  simp only [Nat.div_lt_iff_lt_mul hb, Nat.mul_comm]

/-- Both interval endpoints are the ranks of the block boundaries in
the raw-position list. -/
theorem block_slice_end (b j : ℕ) (xs : List ℕ) (hb : 0 < b) (hs : xs.Pairwise (· ≤ ·)) :
    (positionsBeforeBlock b j xs).length + (positionsInBlock b j xs).length =
      (xs.filter fun p => decide (p < b * (j + 1))).length := by
  have he := sorted_block_slice b j xs hs
  conv_rhs => rw [← he]
  simp only [List.filter_append, List.length_append]
  have hlo : ((positionsBeforeBlock b j xs).filter fun p => decide (p < b * (j + 1))) =
      positionsBeforeBlock b j xs := by
    rw [List.filter_eq_self]
    intro p hp
    have hh : p / b < j := by simpa [positionsBeforeBlock] using (List.mem_filter.mp hp).2
    exact decide_eq_true (by rw [Nat.mul_comm b, ← Nat.div_lt_iff_lt_mul hb]; omega)
  have hmid : ((positionsInBlock b j xs).filter fun p => decide (p < b * (j + 1))) =
      positionsInBlock b j xs := by
    rw [List.filter_eq_self]
    intro p hp
    have hh : p / b = j := by simpa [positionsInBlock] using (List.mem_filter.mp hp).2
    exact decide_eq_true (by rw [Nat.mul_comm b, ← Nat.div_lt_iff_lt_mul hb, hh]; omega)
  have hhi : ((positionsAfterBlock b j xs).filter fun p => decide (p < b * (j + 1))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have hh : j < p / b := by simpa [positionsAfterBlock] using (List.mem_filter.mp hp).2
    simp only [decide_eq_true_eq]
    rw [Nat.mul_comm b, ← Nat.div_lt_iff_lt_mul hb]
    omega
  rw [hlo, hmid, hhi]
  simp

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Packed raw significant positions, in increasing order. This supports
both the new column rank and the endpoints of a changed projection block. -/
structure PositionRankReady {w : ℕ} (m : Mem w) (positions : List ℕ) (r : ℕ) : Prop where
  positionsWord : m.regs 70 = .word (BitVec.ofNat w (pack r positions))
  repeatWord : m.regs 71 = .word (BitVec.ofNat w (ones r positions.length))
  guardWord : m.regs 72 = .word (BitVec.ofNat w (guards r positions.length))
  fieldWidth : m.regs 73 = .word (BitVec.ofNat w r)
  ret : m.regs 68 ≠ .word 0

private theorem loadPositionRank_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (positions : List ℕ) (r x src : ℕ) (h : PositionRankReady m positions r)
    (hq : m.regs src = .word (BitVec.ofNat w x)) :
    run junk (loadPositionRank src) ω ⟨0, m, .running⟩ 6 =
      ⟨5, m.putWords 0 [x, pack r positions, ones r positions.length, guards r positions.length, r], .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadPositionRank, Mem.putWords, Mem.setReg,
    Function.update, hq, h.positionsWord, h.repeatWord, h.guardWord, h.fieldWidth]

private theorem loadPositionRank_closed (src : ℕ) : ClosedFragment (loadPositionRank src) := by
  intro i hi
  have h : i < 6 := hi
  interval_cases i <;> simp [loadPositionRank, Instr.inside]

theorem loadPositionRank_low (src : ℕ) : writesBelow (loadPositionRank src) 5 = true := by
  simp [loadPositionRank, writesBelow, Instr.destination]

attribute [local irreducible] run

theorem rankRawPositions_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (positions : List ℕ) (r x src : ℕ) (h : PositionRankReady m positions r)
    (hq : m.regs src = .word (BitVec.ofNat w x)) (hwidth : 0 < r) (hrw : r ≤ w)
    (hsize : r * positions.length ≤ w) (hx : x < 2 ^ (r - 1))
    (hpositions : ∀ p ∈ positions, p < 2 ^ (r - 1)) (hsort : positions.Pairwise (· ≤ ·)) :
    let out := run junk (rankRawPositions src) ω ⟨0, m, .running⟩ 20
    out.status = .halted ∧ out.mem.regs 0 = .word (BitVec.ofNat w ((positions.filter
      (fun p => decide (p < x))).length)) ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin := by
  intro out
  let a := run junk (loadPositionRank src) ω ⟨0, m, .running⟩ 6
  have ha : a = ⟨5, m.putWords 0 [x, pack r positions, ones r positions.length,
      guards r positions.length, r], .halted⟩ := loadPositionRank_correct junk ω m positions r x src h hq
  let b := run junk rankRows ω ⟨0, a.mem, .running⟩ 13
  have hb : b.status = .halted ∧ b.mem.regs 0 = .word (BitVec.ofNat w ((positions.filter
      (fun p => decide (p < x))).length)) ∧ b.mem.heap = m.heap ∧ b.mem.next = m.next ∧ b.mem.coin = m.coin := by
    dsimp only [b]
    rw [ha]
    exact rankRows_correct junk ω m r x positions hwidth hrw hsize hx hpositions hsort
  have aRet : a.mem.regs 68 ≠ .word 0 := by
    rw [ha]
    simpa [Mem.putWords, Mem.setReg, Function.update] using h.ret
  have trace : FragmentSequenceTrace junk ω 68 (positionRankStages src) 19 m b.mem :=
    .cons (by simp [loadPositionRank]) (loadPositionRank_closed src)
      (writesBelow_private (loadPositionRank_low src) (by decide)) h.ret (congrArg Config.status ha)
        (.consChecked (by decide) (by decide) aRet hb.1 (.nil _))
  have hOut : out = ⟨(linkSequence 68 0 (positionRankStages src)).length, b.mem, .halted⟩ :=
    trace.halt junk ω 68
  rw [hOut]
  exact ⟨rfl, hb.2⟩

theorem prepareBlockEndpoints_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p : ℕ) (hV : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs)
    (hbit : m.regs 35 = .word (BitVec.ofNat w p))
    (hWidth : m.regs 22 = .word (BitVec.ofNat w L.blockWidth)) :
    let b := L.blockWidth
    let j := p / b
    let W := BitVec.ofNat w
    let out := run junk prepareBlockEndpoints ω ⟨0, m, .running⟩ 4
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 74 = .word (W j) ∧ out.mem.regs 75 = .word (W (b * j)) ∧
      out.mem.regs 76 = .word (W (b * (j + 1))) := by
  intro b j W out
  have hcap : b * (2 * L.pairs) ≤ w := by
    simpa [b, Nat.mul_comm, Nat.mul_left_comm] using hV.input_fit
  have hEnd : b * (j + 1) ≤ w := (Nat.mul_le_mul_left b (Nat.succ_le_of_lt hp)).trans hcap
  have hpw : p < 2 ^ w := by
    have hp' := (Nat.div_lt_iff_lt_mul hV.block_pos).mp hp
    rw [Nat.mul_comm] at hp'
    exact (hp'.trans_le hcap).trans Nat.lt_two_pow_self
  have hbw : b < 2 ^ w := by
    have hb : b ≤ b * (2 * L.pairs) := by
      simpa using Nat.mul_le_mul_left b (show 1 ≤ 2 * L.pairs by have := hV.pairs_pos; omega)
    exact (hb.trans hcap).trans_lt Nat.lt_two_pow_self
  have hjw : j < 2 ^ w := (Nat.div_le_self p b).trans_lt hpw
  have hdiv : W p / W b = W j := by
    apply BitVec.eq_of_toNat_eq
    simp only [W, j, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpw,
      Nat.mod_eq_of_lt hbw, Nat.mod_eq_of_lt hjw]
  have hmul : W b * W j = W (b * j) := BitVec.ofNat_mul_ofNat _ _
  have hadd : W (b * j) + W b = W (b * (j + 1)) := by
    dsimp only [W]
    rw [← BitVec.ofNat_add, Nat.mul_succ]
  dsimp only [W, b] at hdiv hmul hadd
  simp [out, W, b, run, Function.iterate_succ_apply', step, prepareBlockEndpoints,
    Mem.setReg, Function.update, BinOp.eval, hbit, hWidth, hdiv, hmul, hadd]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

def readHeaderCells {w : ℕ} (m : Mem w) (block : Block w) (dst source : ℕ) : ℕ → Mem w
  | 0 => m
  | n + 1 =>
    readHeaderCells ((m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source))
      block (dst + 1) (source + 1) n

theorem readHeaderCells_frame {w : ℕ} (m : Mem w) (block : Block w) (dst source n : ℕ) :
    (readHeaderCells m block dst source n).heap = m.heap ∧
      (readHeaderCells m block dst source n).next = m.next ∧
      (readHeaderCells m block dst source n).coin = m.coin := by
  induction n generalizing m dst source with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => exact ih _ _ _

theorem readHeaderCells_outside {w : ℕ} (m : Mem w) (block : Block w) (dst source n r : ℕ)
    (hr : r ≠ 9) (hout : r < dst ∨ dst + n ≤ r) :
    (readHeaderCells m block dst source n).regs r = m.regs r := by
  induction n generalizing m dst source with
  | zero => rfl
  | succ n ih =>
    have hne : r ≠ dst := by rcases hout <;> omega
    have htail : r < dst + 1 ∨ dst + 1 + n ≤ r := by rcases hout <;> omega
    rw [readHeaderCells, ih _ _ _ htail]
    simp [Mem.setReg, Function.update, hr, hne]

theorem readHeaderCells_value {w : ℕ} (m : Mem w) (block : Block w) (dst source n i : ℕ)
    (hdst : 9 < dst) (hi : i < n) :
    (readHeaderCells m block dst source n).regs (dst + i) = block.data (source + i) := by
  induction n generalizing m dst source i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, readHeaderCells]
      rw [readHeaderCells_outside _ _ _ _ _ _ hdst.ne' (Or.inl (by omega))]
      simp [Mem.setReg, Function.update]
    | succ i =>
      rw [readHeaderCells, show dst + (i + 1) = dst + 1 + i by omega, ih _ _ _ i (by omega) (by omega)]
      rw [show source + 1 + i = source + (i + 1) by omega]

private theorem loadHeaderCell_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (block : Block w) (addr dst source : ℕ)
    (hptr : m.regs 8 = .ptr addr) (hheap : m.heap addr = some block)
    (hsize : source < block.size) (hword : source < 2 ^ w) :
    run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadHeaderCell, hptr, hheap, hsize,
    Nat.mod_eq_of_lt hword, Mem.setReg, Function.update]

private theorem loadHeaderCell_closed (dst source : ℕ) :
    ClosedFragment (loadHeaderCell dst source) := by
  intro pc hpc
  have h : pc = 0 ∨ pc = 1 ∨ pc = 2 := by
    change pc < 3 at hpc
    omega
  rcases h with rfl | rfl | rfl <;> simp [loadHeaderCell, Instr.inside]

private theorem loadHeaderCell_private (dst source : ℕ) (hr : dst < 32) :
    PrivateRegister (loadHeaderCell dst source) 32 := by
  intro ins hi
  simp only [loadHeaderCell, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · simp [Instr.destination]
  · simpa only [Instr.destination, ne_eq, Option.some.injEq] using hr.ne
  · decide

theorem loadHeaderCells_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (block : Block w) (addr dst source n : ℕ)
    (hptr : m.regs 8 = .ptr addr) (hheap : m.heap addr = some block)
    (hret : m.regs 32 ≠ .word 0) (hdst : 9 < dst)
    (hreg : dst + n ≤ 32) (hsize : source + n ≤ block.size) (hword : source + n ≤ 2 ^ w) :
    FragmentSequenceTrace junk ω 32 (loadHeaderCells dst source n) (3 * n) m
      (readHeaderCells m block dst source n) := by
  induction n generalizing m dst source with
  | zero => exact .nil m
  | succ n ih =>
    let p := (m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source)
    have hpc : run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3 =
        ⟨2, p, .halted⟩ :=
      loadHeaderCell_correct junk ω m block addr dst source hptr hheap (by omega) (by omega)
    have hp : p.regs 8 = .ptr addr := by
      simp [p, Mem.setReg, Function.update, show 8 ≠ dst by omega, hptr]
    have hr : p.regs 32 ≠ .word 0 := by
      simp [p, Mem.setReg, Function.update, show 32 ≠ dst by omega]
      exact hret
    have htail : FragmentSequenceTrace junk ω 32 (loadHeaderCells (dst + 1) (source + 1) n)
        (3 * n) p (readHeaderCells p block (dst + 1) (source + 1) n) :=
      ih p (dst + 1) (source + 1) hp hheap hr (by omega) (by omega) (by omega) (by omega)
    have htail' : FragmentSequenceTrace junk ω 32 (loadHeaderCells (dst + 1) (source + 1) n) (3 * n)
        (run junk (loadHeaderCell dst source) ω ⟨0, m, .running⟩ 3).mem
        (readHeaderCells p block (dst + 1) (source + 1) n) := by
      rw [hpc]
      exact htail
    have h := FragmentSequenceTrace.cons (code := loadHeaderCell dst source) (t := 3)
      (by simp [loadHeaderCell]) (loadHeaderCell_closed _ _)
      (loadHeaderCell_private _ _ (by omega)) hret (congrArg Config.status hpc) htail'
    simpa only [loadHeaderCells, readHeaderCells, Nat.mul_succ, Nat.add_comm 3] using h

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def afterSlottedHeader {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := ((m.setReg 29 (m.regs 27)).setReg 30 (.word 1)).setReg 31 (.word 1)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 18))).setReg 33 (head.data 18)
  (b.setReg 7 (.word (BitVec.ofNat w 19))).setReg 34 (head.data 19)

private theorem finishSlottedHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr : ℕ) (hsize : 20 ≤ head.size) (hfit : 20 ≤ 2 ^ w)
    (hheap : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr) :
    run junk finishSlottedHeader ω ⟨0, m, .running⟩ 8 =
      ⟨7, afterSlottedHeader m head, .halted⟩ := by
  have h18 : (BitVec.ofNat w 18).toNat = 18 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 18 < 2 ^ w by omega)]
  have h19 : (BitVec.ofNat w 19).toNat = 19 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 19 < 2 ^ w by omega)]
  simp [run, Function.iterate_succ_apply', step, finishSlottedHeader, afterSlottedHeader,
    Mem.setReg, Function.update, hptr, hheap, -BitVec.toNat_ofNat, h18, h19,
    show 18 < head.size by omega, show 19 < head.size by omega]

attribute [local irreducible] run readHeaderCells

set_option maxHeartbeats 1200000 in
theorem loadSlottedNode_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr r s x : ℕ) (head : Block w)
    (hword : 5 ≤ w) (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x)) :
    ∃ out, FragmentSequenceTrace junk ω 32 loadSlottedNodeStages 62 (m.setReg 32 (.word 1)) out ∧
      SlottedLookupReady out L keys slots keyAddr r s x ∧ out.regs 32 ≠ .word 0 ∧
      out.heap = m.heap ∧ out.next = m.next ∧ out.coin = m.coin ∧
      (∀ i, i = 8 ∨ 35 ≤ i → out.regs i = m.regs i) := by
  let a := m.setReg 32 (.word 1)
  let b := readHeaderCells a head 10 0 18
  let c := afterSlottedHeader b head
  have h20 : 20 ≤ 2 ^ w :=
    (show 20 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hword)
  have hpos : 0 < w := by omega
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hpos.ne')] at h
    exact Nat.one_ne_zero h
  have aRet : a.regs 32 ≠ .word 0 := by simpa [a, Mem.setReg, Function.update] using hOne
  have aPtr : a.regs 8 = .ptr addr := by simpa [a, Mem.setReg, Function.update] using hptr
  have trA : FragmentSequenceTrace junk ω 32 (loadHeaderCells 10 0 18) 54 a b :=
    loadHeaderCells_trace junk ω a head addr 10 0 18 aPtr hnode.header aRet
      (by decide) (by decide) ((show 18 ≤ 20 by decide).trans hnode.headerSize)
      ((show 18 ≤ 20 by decide).trans h20)
  have bValue i (hi : i < 18) : b.regs (10 + i) = head.data i := by
    simpa only [Nat.zero_add, b] using readHeaderCells_value a head 10 0 18 i (by decide) hi
  have bFrame : b.heap = m.heap ∧ b.next = m.next ∧ b.coin = m.coin := readHeaderCells_frame a head 10 0 18
  have bKeep i (hn : i ≠ 9) (hi : i < 10 ∨ 28 ≤ i) : b.regs i = a.regs i :=
    readHeaderCells_outside _ _ _ _ _ _ hn hi
  have bRet : b.regs 32 ≠ .word 0 := by rw [bKeep _ (by decide) (Or.inr (by decide))]; exact aRet
  have bPtr : b.regs 8 = .ptr addr := (bKeep _ (by decide) (Or.inl (by decide))).trans aPtr
  have bHead : b.heap addr = some head := by rw [bFrame.1]; exact hnode.header
  have cLow i (hl : 10 ≤ i) (hh : i ≤ 28) : c.regs i = b.regs i := by
    simp [c, afterSlottedHeader, Mem.setReg, Function.update, show i ≠ 7 by omega,
      show i ≠ 29 by omega, show i ≠ 30 by omega, show i ≠ 31 by omega, show i ≠ 33 by omega,
      show i ≠ 34 by omega]
  have cFirst : WordBundle c 10 L.firstWords := by
    intro i hi
    have hn : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [cLow _ (by omega) (by omega), bValue _ (by omega), hnode.firstWords i hi]
  have cSecond : WordBundle c 15 L.secondWords := by
    intro i hi
    have hn : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [cLow _ (by omega) (by omega), show 15 + i = 10 + (5 + i) by omega,
      bValue _ (by omega), hnode.secondWords i hi]
  have cRows : WordBundle c 21 (fixedMatchWords keys L.positions r) := by
    intro i hi
    have hn : i < 5 := by simpa [fixedMatchWords] using hi
    rw [cLow _ (by omega) (by omega), show 21 + i = 10 + (11 + i) by omega,
      bValue _ (by omega), hnode.matchingWords i hi]
  have cMask : c.regs 26 = .word (BitVec.ofNat w L.mask) := by
    rw [cLow _ (by decide) (by decide), show 26 = 10 + 16 by decide, bValue _ (by decide), hnode.mask]
  have cInput : c.regs 28 = .word (BitVec.ofNat w x) := by
    rw [cLow _ (by decide) (by decide), bKeep _ (by decide) (Or.inr le_rfl)]
    simpa [a, Mem.setReg, Function.update] using hinput
  have cRet : c.regs 32 ≠ .word 0 := by
    simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using bRet
  have cReady : SlottedLookupReady c L keys slots keyAddr r s x := by
    refine ⟨⟨cFirst, cSecond, cMask, cInput, ?_⟩, cRows, ?_, ?_, ?_, ?_, hnode.keyBlock.copy bFrame.1⟩
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hOne
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using (bValue 17 (by decide)).trans hnode.pointer
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hOne
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hnode.slotWord
    · simpa [c, afterSlottedHeader, Mem.setReg, Function.update] using hnode.slotWidth
  have cRun : run junk finishSlottedHeader ω ⟨0, b, .running⟩ 8 = ⟨7, c, .halted⟩ :=
    finishSlottedHeader_correct junk ω b head addr hnode.headerSize h20 bHead bPtr
  obtain ⟨closed, priv⟩ := checkLinkedFragment_sound (show checkLinkedFragment finishSlottedHeader 32 = true by decide)
  have hcTrace : FragmentSequenceTrace junk ω 32 [finishSlottedHeader] 8 b c := by
    have htail : FragmentSequenceTrace junk ω 32 [] 0 (run junk finishSlottedHeader ω ⟨0, b, .running⟩ 8).mem c := by
      rw [cRun]
      exact .nil _
    exact .cons (by decide) closed priv bRet (congrArg Config.status cRun) htail
  have cKeep i (hi : i = 8 ∨ 35 ≤ i) : c.regs i = m.regs i := by
    have hcb : c.regs i = b.regs i := by
      simp [c, afterSlottedHeader, Mem.setReg, Function.update, show i ≠ 7 by omega,
        show i ≠ 29 by omega, show i ≠ 30 by omega, show i ≠ 31 by omega, show i ≠ 33 by omega,
        show i ≠ 34 by omega]
    rw [hcb, bKeep _ (by omega) (by omega)]
    simp [a, Mem.setReg, Function.update, show i ≠ 32 by omega]
  exact ⟨c, trA.append hcTrace, cReady, cRet, bFrame.1, bFrame.2.1, bFrame.2.2, cKeep⟩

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

theorem commitHeader_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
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

/-- The basic header writeback preserves capacity, ownership and all
additional header cells. -/
structure HeaderTailFrame {w : ℕ} (before after : Block w) : Prop where
  size : after.size = before.size
  owner : after.callerOwned = before.callerOwned
  data : ∀ i, 20 ≤ i → after.data i = before.data i

/-- The fixed-length writeback takes 61 instructions and preserves the
heap outside the header block, total space, allocator and coin cursor. -/
theorem commitSlottedHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr : ℕ) (hword : 5 ≤ w) (hsize : 20 ≤ head.size)
    (hh : m.heap addr = some head) (hown : head.callerOwned = false)
    (hptr : m.regs 8 = .ptr addr) (hret : m.regs 32 ≠ .word 0) :
    let out := run junk commitSlottedHeader ω ⟨0, m, .running⟩ 61
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧
      ∃ B, out.mem.heap addr = some B ∧ HeaderTailFrame head B ∧
        (∀ i, i < 20 → B.data i = m.regs (40 + i)) := by
  intro out
  have hfit : 20 ≤ 2 ^ w :=
    (show 20 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hword)
  obtain ⟨mem, B, tr, hMem, hSize, hOwn, hData, hHeap, hNext, hCoin⟩ :=
    commitHeader_trace junk ω m head addr 0 20 hh hptr hret hown hsize hfit
  have hOut : out = ⟨(linkSequence 32 0 (commitHeaderStages 0 20)).length, mem, .halted⟩ :=
    tr.halt junk ω 32
  rw [hOut]
  refine ⟨rfl, hNext, hCoin, ?_, hHeap, B, hMem, ⟨hSize, hOwn, ?_⟩, ?_⟩
  · unfold Mem.space
    rw [hNext]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : i = addr
    · subst i
      simp [hMem, hh, hSize, hOwn]
    · rw [hHeap _ he]
  · intro i hi
    simpa [Nat.not_lt_of_ge hi] using hData i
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
      blockSizes out.mem = blockSizes m ∧
      ∃ B, SlottedHeapNode out.mem addr keyAddr L keys slots r s B ∧ HeaderTailFrame head B := by
  intro out
  obtain ⟨hHalt, hNext, hCoin, hSpace, hOther, B, hB, hFrame, hData⟩ :=
    commitSlottedHeader_correct junk ω m head addr hword hsize hh hown hptr hret
  have hBlocks : blockSizes out.mem = blockSizes m := by
    funext i
    by_cases hi : i = addr
    · subst i
      simp [out, blockSizes, hB, hh, hFrame.size]
    · simp [out, blockSizes, hOther i hi]
  refine ⟨hHalt, hNext, hCoin, hSpace, hBlocks, B, ?_, hFrame⟩
  refine ⟨hB, by simpa [hFrame.size] using hsize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧ blockSizes out.mem = blockSizes m := by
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
  refine ⟨rfl, haR, attach_key_to_row hcopy hBlockA hleft hsize hfree hkey, ?_, haN, haC, ?_, ?_⟩
  · rw [updateKeyBlock_space _ _ _ _ _ hBlockA]
    unfold Mem.space
    rw [haN, haM]
  · intro j hj
    simp [updateKeyBlock, hj, haM]
  · funext j
    by_cases hj : j = addr
    · subst j
      simp [blockSizes, updateKeyBlock, fillKeySlot, hblock]
    · simp [blockSizes, updateKeyBlock, hj, haM]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem guards_eq_shifted_ones (r n : ℕ) :
    guards r n = ones r n <<< (r - 1) := by
  rw [Nat.shiftLeft_eq]
  induction n with
  | zero => simp [guards, ones, pack]
  | succ n ih =>
    change 2 ^ r * guards r n + 2 ^ (r - 1) =
      (2 ^ r * ones r n + 1) * 2 ^ (r - 1)
    rw [ih]
    ring

set_option maxHeartbeats 800000 in
theorem makeFieldMasks_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 0 < r) (hwidth : r ≤ w) (hfit : r * n ≤ w) :
    let W := BitVec.ofNat w
    let start := (m.setReg 0 (.word (W r))).setReg 1 (.word (W n))
    let f := run junk makeFieldMasks ω ⟨0, start, .running⟩ 10
    f.status = .halted ∧ f.mem.regs 5 = .word (W (ones r n)) ∧
      f.mem.regs 6 = .word (W (guards r n)) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W start f
  let numerator := (2 : ℕ) ^ (r * n) - 1
  let denominator := (2 : ℕ) ^ r - 1
  have hw : 0 < w := hr.trans_le hwidth
  have hw_r : r < 2 ^ w := hwidth.trans_lt Nat.lt_two_pow_self
  have hw_p : r * n < 2 ^ w := hfit.trans_lt Nat.lt_two_pow_self
  have hw_q : r - 1 < 2 ^ w := (Nat.sub_le _ _).trans_lt hw_r
  have hn : numerator < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right (by decide) hfit)
  have hd : denominator < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right (by decide) hwidth)
  have hm : W r * W n = W (r * n) := BitVec.ofNat_mul_ofNat _ _
  have hnum : (1#w <<< (W (r * n)).toNat) - 1#w = W numerator := word_mask w _ hw hw_p
  have hden : (1#w <<< (W r).toNat) - 1#w = W denominator := word_mask w _ hw hw_r
  have hsub : W r - 1#w = W (r - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (Nat.one_lt_two_pow hw.ne') hr
  have hdiv : W numerator / W denominator = W (ones r n) := by
    apply BitVec.eq_of_toNat_eq
    have hx : numerator / denominator < 2 ^ w := (Nat.div_le_self _ _).trans_lt hn
    have he := repeat_word_division r n hr
    change numerator / denominator = ones r n at he
    rw [← he]
    simp only [W, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hx]
  have hshift : W (ones r n) <<< (W (r - 1)).toNat = W (guards r n) := by
    rw [word_shl _ _ _ hw_q, ← guards_eq_shifted_ones]
  dsimp only [W] at hm hnum hden hsub hdiv hshift
  simp [f, start, W, run, Function.iterate_succ_apply', step, makeFieldMasks, Mem.setReg,
    Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    hm, hnum, hden, hsub, hdiv, hshift]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Append the highest broadcast bit when increasing the row count. -/
theorem ones_succ_top (r n : ℕ) : ones r (n + 1) = ones r n + 2 ^ (r * n) := by
  change pack r (List.replicate (n + 1) 1) = _
  rw [List.replicate_add, pack_append]
  simp [pack, ones, Nat.add_comm]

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
    rw [word_shl w _ _ hgrad, guards_eq_shifted_ones]
  dsimp only [W] at hmul htop hsum hcap hguard
  simp [run, Function.iterate_succ_apply', step, finishInsertionStaging, afterInsertionStaging,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, -BitVec.toNat_mul, -BitVec.toNat_sub,
    -BitVec.shiftLeft_add_distrib, hn, hwidth, hrep]
  rw [hmul, htop, hsum, hcap, hguard]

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

/-- A nonempty guard word exposes the exact row count through one
most-significant-bit operation and a division by the row width. -/
theorem guards_log2 (r n : ℕ) (hr : 0 < r) (hn : 0 < n) :
    (guards r n).log2 = r * n - 1 := by
  have hpow : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
  have hhi : guards r n < 2 ^ (r * n) := by
    simpa only [guards, List.length_replicate] using pack_bound r (List.replicate n (2 ^ (r - 1)))
      (fun x hx => (List.mem_replicate.mp hx).2.symm ▸ hpow)
  have hlo : 2 ^ (r * n - 1) ≤ guards r n := by
    have hlen : n = (n - 1) + 1 := by omega
    have he : r * n - 1 = r * (n - 1) + (r - 1) := by
      have h := congrArg (r * ·) hlen
      rw [Nat.mul_succ] at h
      omega
    rw [he, pow_add]
    conv_rhs => rw [hlen]
    unfold guards
    rw [List.replicate_add, pack_append]
    simp [pack]
  have hne : guards r n ≠ 0 := (Nat.two_pow_pos _).trans_le hlo |>.ne'
  apply (Nat.log2_eq_iff hne).mpr
  refine ⟨hlo, ?_⟩
  have hpos : 0 < r * n := Nat.mul_pos hr hn
  simpa only [Nat.sub_add_cancel hpos] using hhi

structure RowRuntimeInputs {w : ℕ} (m : Mem w) (keys oldCols newCols : List ℕ)
    (query first r s col witness rank : ℕ) : Prop where
  rows : WordBundle m 21 (fixedMatchWords keys oldCols r)
  matchedIndex : m.regs 38 = .word (BitVec.ofNat w witness)
  insertIndex : m.regs 39 = .word (BitVec.ofNat w rank)
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  column : m.regs 77 = .word (BitVec.ofNat w col)
  projectedWitness : m.regs 80 = .word (BitVec.ofNat w (project newCols first.testBit))
  newDirection : m.regs 81 = .word (BitVec.ofNat w
    (if query.testBit (branchBit query first) then 1 else 0))
  oldDirection : m.regs 82 = .word (BitVec.ofNat w
    (if first.testBit (branchBit query first) then 1 else 0))
  ret : m.regs 32 ≠ .word 0

set_option maxHeartbeats 1400000 in
theorem prepareRuntimeRowInsert_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys oldCols newCols : List ℕ) (query first r s col witness rank : ℕ)
    (h : RowRuntimeInputs m keys oldCols newCols query first r s col witness rank)
    (hne : keys ≠ []) (hcol : col < r) (hfit : r * keys.length ≤ w) :
    let a := makeRowInsertionArgs keys.toFinset keys oldCols newCols query first r col witness (r * rank)
    let b := (m.setReg 7 (.word 1)).putWords 13 a.words
    let c := (b.setReg 63 (.word (BitVec.ofNat w (s * rank)))).putWords 65 [keys.length, r, ones r keys.length]
    run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21 = ⟨20, c, .halted⟩ := by
  intro a b c
  let W := BitVec.ofNat w
  let n := keys.length
  have hn : 0 < n := List.length_pos_iff.mpr hne
  have hr : 0 < r := (Nat.zero_le col).trans_lt hcol
  have hrw : r ≤ w :=
    (show r ≤ r * n by simpa using Nat.mul_le_mul_left r (show 1 ≤ n by omega)).trans hfit
  have hw : 0 < w := hr.trans_le hrw
  have hOne := Nat.one_lt_two_pow hw.ne'
  have hG := guards_log2 r n hr hn
  have hguard : (W (guards r n)).toNat = guards r n := by
    have hbound : guards r n < 2 ^ (r * n) := by
      have htop : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
      simpa only [guards, List.length_replicate] using pack_bound r (List.replicate n (2 ^ (r - 1)))
        (fun x hx => (List.mem_replicate.mp hx).2.symm ▸ htop)
    simp [W, Nat.mod_eq_of_lt (hbound.trans_le (Nat.pow_le_pow_right (by decide) hfit))]
  have hm1 : W witness * W r = W (r * witness) := by rw [Nat.mul_comm r witness]; exact BitVec.ofNat_mul_ofNat _ _
  have hm2 : W rank * W r = W (r * rank) := by rw [Nat.mul_comm r rank]; exact BitVec.ofNat_mul_ofNat _ _
  have hm3 : W rank * W s = W (s * rank) := by rw [Nat.mul_comm s rank]; exact BitVec.ofNat_mul_ofNat _ _
  have hadd : W col + 1#w = W (col + 1) := (BitVec.ofNat_add _ _).symm
  have hsub : W r - W (col + 1) = W (r - 1 - col) := by
    have hc : col + 1 ≤ r := hcol
    have hcw : col + 1 < 2 ^ w := (hc.trans hrw).trans_lt Nat.lt_two_pow_self
    dsimp only [W]
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ hcw hc]
    congr 1
    omega
  have hCountAdd : W (r * n - 1) + 1#w = W (r * n) := by
    dsimp only [W]
    rw [show (1#w) = BitVec.ofNat w 1 from rfl, ← BitVec.ofNat_add,
      Nat.sub_add_cancel (Nat.mul_pos hr hn)]
  have hCountDiv : W (r * n) / W r = W n := by
    have ht : r * n < 2 ^ w := hfit.trans_lt Nat.lt_two_pow_self
    have hrr : r < 2 ^ w := hrw.trans_lt Nat.lt_two_pow_self
    have hnn : n < 2 ^ w := by
      have hle : n ≤ r * n := by simpa using Nat.mul_le_mul_right n hr
      exact hle.trans_lt ht
    apply BitVec.eq_of_toNat_eq
    simp only [W, BitVec.toNat_udiv, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hrr, Nat.mod_eq_of_lt hnn,
      Nat.mul_comm r n, Nat.mul_div_cancel _ hr]
  have hb := h.rows 0 (by simp [fixedMatchWords])
  have hc := h.rows 1 (by simp [fixedMatchWords])
  have ho := h.rows 2 (by simp [fixedMatchWords])
  have hg := h.rows 3 (by simp [fixedMatchWords])
  have hd := h.rows 4 (by simp [fixedMatchWords])
  simp [fixedMatchWords] at hb hc ho hg hd
  dsimp only [W, n] at hm1 hm2 hm3 hadd hsub hCountAdd hCountDiv hguard hG
  simp [a, b, c, run, Function.iterate_succ_apply', step, prepareRuntimeRowInsert,
    Mem.putWords, Mem.setReg, Function.update, BinOp.eval, makeRowInsertionArgs, RowInsertionArgs.words,
    hb, hc, ho, hg, hd, h.matchedIndex, h.insertIndex, h.slotWidth, h.column, h.projectedWitness,
    h.newDirection, h.oldDirection, -BitVec.toNat_ofNat, -BitVec.toNat_udiv]
  rw [hm1, hm2, hm3, hadd, hsub, hguard, hG, hCountAdd, hCountDiv]

attribute [local irreducible] run

theorem prepareRuntimeRowInsert_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys oldCols newCols : List ℕ) (query first r s col witness rank : ℕ)
    (h : RowRuntimeInputs m keys oldCols newCols query first r s col witness rank)
    (hne : keys ≠ []) (hcol : col < r) (hfit : r * keys.length ≤ w) :
    let a := makeRowInsertionArgs keys.toFinset keys oldCols newCols query first r col witness (r * rank)
    let f := run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      RowInsertionReady f.mem a ∧ f.mem.regs 63 = .word (BitVec.ofNat w (s * rank)) ∧
      WordBundle f.mem 65 [keys.length, r, ones r keys.length] := by
  intro a f
  have hOut := prepareRuntimeRowInsert_state junk ω m keys oldCols newCols query first r s col witness rank
    h hne hcol hfit
  dsimp only at hOut
  change run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21 = _ at hOut
  change (run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21).status = _ ∧
    (run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21).mem.heap = _ ∧
    (run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21).mem.next = _ ∧
    (run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21).mem.coin = _ ∧
    RowInsertionReady (run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21).mem _ ∧
    (run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21).mem.regs 63 = _ ∧
    WordBundle (run junk prepareRuntimeRowInsert ω ⟨0, m, .running⟩ 21).mem 65 _
  rw [hOut]
  refine ⟨rfl, by simp [Mem.setReg], by simp [Mem.setReg], by simp [Mem.setReg], ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    have hn : j < 13 := by simpa [a, RowInsertionArgs.words] using hj
    rw [Mem.putWords_outside _ _ _ _ (Or.inl (by omega))]
    simp only [Mem.setReg, Function.update_of_ne (show 13 + j ≠ 63 by omega)]
    exact Mem.putWords_at _ _ _ _ hj
  · simpa [a, RowInsertionArgs.words, makeRowInsertionArgs, Mem.putWords, Mem.setReg, Function.update] using h.ret
  · rw [Mem.putWords_outside _ _ _ _ (Or.inl (by decide))]
    simp [Mem.setReg]
  · intro i hi
    exact Mem.putWords_at _ _ _ _ hi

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
      out.next = m.next ∧ out.coin = m.coin ∧ out.space = m.space ∧ blockSizes out = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.heap j = m.heap j) ∧
      ∃ B, SlottedHeapNode out addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s B ∧ HeaderTailFrame head B := by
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
      b.mem.next = m.next ∧ b.mem.coin = m.coin ∧
      (∀ j, j ≠ keyAddr → b.mem.heap j = m.heap j) ∧ blockSizes b.mem = blockSizes m := by
    dsimp only [b]
    rw [ha]
    exact insertSlottedKey_correct junk ω base keyAddr block ls hs lk hk s slot query hKeyBase hblock
      hleft hspare hfree hquery hsw hfitS hls hhs hslot hPtrBase hQueryBase hRetBase
  obtain ⟨hbH, hbSlots, hbKeys, hbSpace, hbNext, hbCoin, hbHeap, hbSizes⟩ := hb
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
  obtain ⟨hdH, hdNext, hdCoin, hdSpace, hdSizes, hdRep⟩ := commitSlottedNode_correct junk ω c.mem
    L head newKeys newSlots addr keyAddr r s hword hhsize hcHead hown hsep
    (hbKeys.copy hcHeap) hcPtr hcRet cStage
  obtain ⟨_, _, _, _, hdOther, _, _, _, _⟩ :=
    commitSlottedHeader_correct junk ω c.mem head addr hword hhsize hcHead hown hcPtr hcRet
  have haR : a.mem.regs 68 ≠ .word 0 := by rw [aKeep _ (by decide) (by decide) (by decide)]; exact hprep.ret
  have hbR : b.mem.regs 68 ≠ .word 0 := by rw [bKeep _ (by decide)]; exact haR
  have hcR : c.mem.regs 68 ≠ .word 0 := by rw [cKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbR
  have htrace : FragmentSequenceTrace junk ω 68 finishPreparedNodeInsertStages 94 m d.mem :=
    .consChecked (by decide) (by decide) hprep.ret (by change a.status = .halted; rw [ha])
      (.consChecked (by decide) (by decide) haR hbH
        (.consChecked (by decide) (by decide) hbR (by change c.status = .halted; rw [hc])
          (.consChecked (by decide) (by decide) hcR hdH (.nil _))))
  exact ⟨d.mem, htrace, hdNext.trans (hcNext.trans hbNext), hdCoin.trans (hcCoin.trans hbCoin),
    hdSpace.trans (hcSpace.trans hbSpace), hdSizes.trans ((blockSizes_congr hcHeap).trans hbSizes),
    (fun j ha hk => (hdOther j ha).trans ((congrFun hcHeap j).trans (hbHeap j hk))), hdRep⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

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
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧
      out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
      ∃ head old, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head ∧
        m.heap addr = some old ∧ HeaderTailFrame old head := by
  intro out
  let a := run junk updateRows ω ⟨0, m, .running⟩ t
  obtain ⟨hHalt, hHeap, hNext, hCoin, hCare, hBranch⟩ := hrow
  have aKeep (j : ℕ) (hj : 32 ≤ j) : a.mem.regs j = m.regs j :=
    run_preserves_high junk ω hLow ⟨0, m, .running⟩ t j hj
  have aReady := h.stage.copy (fun i hi => aKeep i (by omega))
  have aRet : a.mem.regs 32 ≠ .word 0 := by rw [aKeep _ le_rfl]; exact h.innerReturn
  obtain ⟨head, hh, hsize, hown⟩ := h.header
  obtain ⟨block, hblock, hfree⟩ := h.keySlot
  obtain ⟨b, btrace, bNext, bCoin, bSpace, bSizes, bOther, newHead, bNode, bFrame⟩ :=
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
  have hPrivate : ∀ code ∈ finishPreparedNodeInsertStages, PrivateRegister code 62 := by
    intro code hc
    have hall : finishPreparedNodeInsertStages.all (fun c => c.all
        (fun op => decide (op.destination ≠ some 62))) = true := by decide
    intro op hop he
    have hn := List.all_eq_true.mp (List.all_eq_true.mp hall _ hc) op hop
    simp [he] at hn
  have traceKeep {codes : List Program} {ticks : ℕ} {start out : Mem w}
      (tr : FragmentSequenceTrace junk ω 68 codes ticks start out)
      (hp : ∀ code ∈ codes, PrivateRegister code 62) : out.regs 62 = start.regs 62 := by
    induction tr with
    | nil => rfl
    | @cons code rest m out t T hlen hclosed hpriv hret hhalt tail ih =>
      exact (ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))).trans
        (run_private_register junk ω (hp code List.mem_cons_self) ⟨0, m, .running⟩ t)
  have hSlot := (traceKeep btrace hPrivate).trans ((aKeep 62 (by decide)).trans h.stage.slotIndex)
  exact ⟨rfl, bNext.trans hNext, bCoin.trans hCoin, bSpace.trans hSpace, bSizes.trans (blockSizes_congr hHeap),
    fun j ha hk => (bOther j ha hk).trans (congrFun hHeap j), hSlot, newHead, head, bNode, hh, bFrame⟩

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
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧
      out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
      ∃ head old, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head ∧
        m.heap addr = some old ∧ HeaderTailFrame old head := by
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
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧
      out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
      ∃ head old, SlottedHeapNode out.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s head ∧
        m.heap addr = some old ∧ HeaderTailFrame old head := by
  apply runPreparedNodeInsert_correct junk ω m L insertFusionRowsNewColumn 105 lk hk ls hs addr keyAddr query slot r s h
    (by decide) (by decide) (by decide)
  rw [insert_row_key_set, hcolumns]
  rw [hcolumns] at hrow hsort hwidth
  exact insertFusionRowsNewColumn_correct junk ω m hmatch hquery lk hk earlier later r i hi hfirst hcover
    (fun k hk => List.mem_toFinset.mpr hk) hpivot hsort hwidth h.allRowsFit hrow hr

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem SlotAvailability.take_free {capacity mask : ℕ} {lo hi : List ℕ}
    (h : SlotAvailability capacity mask (lo ++ hi)) (hn : mask ≠ 0) :
    let i := mask.log2
    let next := mask ^^^ 2 ^ i
    i < capacity ∧ i ∉ lo ++ hi ∧ SlotAvailability capacity next (lo ++ i :: hi) := by
  intro i next
  have hIndex : i < capacity := (Nat.log2_lt hn).mpr h.fits
  have hbit : mask.testBit i = true := Nat.testBit_log2 hn
  have hf : i ∉ lo ++ hi := (h.free i hIndex).mp hbit
  refine ⟨hIndex, hf, ?_, ?_, ?_⟩
  · exact Nat.xor_lt_two_pow h.fits (Nat.pow_lt_pow_right (by decide) hIndex)
  · intro j hj
    simp only [List.mem_append, List.mem_cons] at hj
    rcases hj with hj | rfl | hj
    · exact h.liveFits j (List.mem_append_left _ hj)
    · exact hIndex
    · exact h.liveFits j (List.mem_append_right _ hj)
  · intro j hj
    dsimp only [next]
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases he : j = i
    · subst j
      simp [hbit]
    · simp only [he, Ne.symm he, decide_false, Bool.xor_false, h.free j hj, List.mem_append, List.mem_cons,
        false_or]

theorem SlotAvailability.nonzero_of_room {capacity mask : ℕ} {slots : List ℕ}
    (h : SlotAvailability capacity mask slots) (hroom : slots.length < capacity) : mask ≠ 0 := by
  intro hm
  subst mask
  have hfull : Finset.range capacity ⊆ slots.toFinset := by
    intro i hi
    have hbound := Finset.mem_range.mp hi
    apply List.mem_toFinset.mpr
    by_contra hn
    have hb := (h.free i hbound).mpr hn
    simp at hb
  have hc := Finset.card_le_card hfull
  have hl := List.toFinset_card_le slots
  simp only [Finset.card_range] at hc
  omega

def releaseFusionSlot : Program :=
  [.const 2 1, .bin .shl 2 2 1, .bin .or 0 0 2, .halt]

theorem takeFusionSlot_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (capacity mask : ℕ) (lo hi : List ℕ) (hw : capacity ≤ w)
    (h : SlotAvailability capacity mask (lo ++ hi)) (hin : m.regs 0 = .word (BitVec.ofNat w mask)) :
    let W := BitVec.ofNat w
    let f := run junk takeFusionSlot ω ⟨0, m, .running⟩ 9
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ((mask = 0 ∧ f.mem.regs 3 = .word 0 ∧ f.mem.regs 0 = .word 0) ∨
        ∃ slot next, slot < capacity ∧ slot ∉ lo ++ hi ∧
          f.mem.regs 3 = .word 1 ∧ f.mem.regs 1 = .word (W slot) ∧ f.mem.regs 0 = .word (W next) ∧
          SlotAvailability capacity next (lo ++ slot :: hi)) := by
  intro W f
  by_cases hn : mask = 0
  · subst mask
    simp [f, run, Function.iterate_succ_apply', step, takeFusionSlot, hin, Mem.setReg, Function.update]
  · let slot := mask.log2
    let next := mask ^^^ 2 ^ slot
    have hmaskFit : mask < 2 ^ w := h.fits.trans_le (Nat.pow_le_pow_right (by decide) hw)
    obtain ⟨hslot, hfree, hnext⟩ := h.take_free hn
    have hslotFit : slot < 2 ^ w := hslot.trans_le hw |>.trans Nat.lt_two_pow_self
    have hm : (W mask).toNat = mask := by simp [W, Nat.mod_eq_of_lt hmaskFit]
    have hword : (W mask) ≠ 0#w := by
      intro he
      exact hn (hm.symm.trans (congrArg BitVec.toNat he))
    have htop : 1#w <<< (W slot).toNat = W (2 ^ slot) := by
      simpa only [Nat.shiftLeft_eq, one_mul] using word_shl w 1 slot hslotFit
    have hx : W mask ^^^ W (2 ^ slot) = W next := BitVec.ofNat_xor.symm
    have htrace : f = ⟨8, ((((m.setReg 3 (.word 0)).setReg 1 (.word (W slot))).setReg 2
      (.word (W (2 ^ slot)))).setReg 0 (.word (W next))).setReg 3 (.word 1), .halted⟩ := by
      dsimp only [W, slot] at hm hword htop hx
      simp [f, W, slot, run, Function.iterate_succ_apply', step, takeFusionSlot, hin,
        Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_xor,
        -BitVec.ofNat_pow, hword, hm, htop, hx]
    rw [htrace]
    refine ⟨rfl, rfl, rfl, rfl, Or.inr ⟨slot, next, hslot, hfree, ?_, ?_, ?_, hnext⟩⟩ <;>
      simp [Mem.setReg, Function.update]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionLayout.Valid.addPosition {L : ProjectionLayout} {w : ℕ}
    (h : L.Valid w) (p : ℕ)
    (hp : p / L.blockWidth < 2 * L.pairs) (hmask : L.mask.testBit p = true)
    (hfit : L.flagsWidth * (L.positions.length + 1) ≤ w)
    (hcount : L.positions.length + 1 ≤ L.flagsWidth) : (L.addPosition p).Valid w := by
  refine ⟨h.block_pos, h.pairs_pos, h.input_fit, h.mask_fit, h.shifts_fit, h.maxShift_lt,
    h.carry_bound, ?_, h.disjoint, h.packed_fit, h.offset_lt, h.scatter_fit, h.flags_fit, ?_, ?_⟩
  · intro q hq
    have he : q = p ∨ q ∈ L.positions := (List.mem_orderedInsert (· ≤ ·)).mp hq
    rcases he with rfl | he
    · exact ⟨hp, hmask⟩
    · exact h.support q he
  · simpa only [ProjectionLayout.addPosition, List.orderedInsert_length] using hfit
  · simpa only [ProjectionLayout.addPosition, List.orderedInsert_length] using hcount

theorem takeWhile_lt_filter (p : ℕ) (positions : List ℕ) (h : positions.Pairwise (· ≤ ·)) :
    (positions.takeWhile fun q => decide (q < p)) =
    (positions.filter fun q => decide (q < p)) := by
  induction positions with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp h
    by_cases hq : q < p
    · simp [hq, ih ht]
    · have he : (qs.filter fun a => decide (a < p)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have hpa : p ≤ a := (Nat.le_of_not_gt hq).trans (hh a ha)
        simpa only [decide_eq_true_eq] using Nat.not_lt_of_ge hpa
      simp [hq, he]

set_option maxHeartbeats 1300000 in
/-- Insert the new multiplier at its strict rank among the old raw
bit positions. The insertion preserves the order of all old columns. -/
theorem insertProjectionFactor_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (p : ℕ) (h : L.Valid w) (hsorted : L.positions.Pairwise (· ≤ ·))
    (hfit : L.flagsWidth * (L.positions.length + 1) ≤ w) :
    let W := BitVec.ofNat w
    let i := (L.positions.filter fun q => decide (q < p)).length
    let r := L.flagsWidth
    let v := reorderFactor L.blockWidth L.bitOffset L.shift p
    let start := m.putWords 0 [pack r (reorderFields L), r * i, r, v]
    let f := run junk insertPackedRow ω ⟨0, start, .running⟩ 10
    f.status = .halted ∧
      f.mem.regs 0 = .word (W (pack r (reorderFields (L.addPosition p)))) ∧
      f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  intro W i r v start f
  let small := L.positions.takeWhile (fun q => decide (q < p))
  let large := L.positions.dropWhile (fun q => decide (q < p))
  let f0 := reorderFactor L.blockWidth L.bitOffset L.shift
  let a := small.map f0
  let b := large.map f0
  have hs : small ++ large = L.positions := List.takeWhile_append_dropWhile
  have hin : a ++ b = reorderFields L := by
    change small.map f0 ++ large.map f0 = (L.positions.map f0)
    rw [← List.map_append, hs]
  have hout : a ++ v :: b = reorderFields (L.addPosition p) := by
    change small.map f0 ++ f0 p :: large.map f0 = (L.positions.orderedInsert (· ≤ ·) p).map f0
    rw [List.orderedInsert_eq_take_drop (· ≤ ·) p L.positions]
    simp only [Nat.not_le, List.map_append, List.map_cons, small, large]
  have hlen : a.length = i := by
    change (small.map f0).length = _
    rw [List.length_map]
    exact congrArg List.length (takeWhile_lt_filter p L.positions hsorted)
  have hfit' : r * (a ++ v :: b).length ≤ w := by
    rw [hout]
    simpa only [reorderFields, List.length_map, ProjectionLayout.addPosition,
      List.orderedInsert_length, r] using hfit
  have hr : 0 < r := (Nat.zero_le _).trans_lt h.offset_lt
  have hfield (xs : List ℕ) : ∀ q ∈ xs.map f0, q < 2 ^ r := by
    intro q hq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
    exact reorderFactor_fit h v
  have hrn := insertPackedRow_correct junk ω m r a b v hr hfit'
    (hfield small) (hfield large)
  dsimp only at hrn
  rw [hin, hlen, hout] at hrn
  exact hrn

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

/-- The old columns together with the discrepancy bit cover every branch
test of the trie after inserting the new key. -/
theorem covers_after_key_insert {keys : Finset ℕ} {query first : ℕ} {columns : List ℕ}
    (ha : Matches keys query first) (hx : query ∉ keys) (hc : Covers keys columns)
    (hp : branchBit query first ∈ columns) :
    Covers (insert query keys) columns := by
  intro key hk p hcare
  rcases Finset.mem_insert.mp hk with he | hm
  · subst key
    rcases (cares_insert_new ha hx).mp hcare with he | ⟨_, htest⟩
    · rw [he]
      exact hp
    · exact hc first ha.1 p htest
  · rcases (cares_insert_existing ha hx hm).mp hcare with htest | ⟨he, _⟩
    · exact hc key hm p htest
    · rw [he]
      exact hp

private theorem dropWhile_ge_query (keys : List ℕ) (x : ℕ) (hs : keys.Pairwise (· < ·)) :
    ∀ y ∈ keys.dropWhile (fun k => decide (k < x)), x ≤ y := by
  induction keys with
  | nil => simp
  | cons a keys ih =>
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hs
    intro y hy
    by_cases hax : a < x
    · exact ih htail y (by simpa [List.dropWhile, hax] using hy)
    · have hm : y ∈ a :: keys := by simpa [List.dropWhile, hax] using hy
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · exact (Nat.le_of_not_gt hax).trans (ha y hm).le

/-- The strict rank splits a sorted node into the keys before and after
the inserted key. Rejoining at that split preserves the rank order. -/
theorem sorted_key_insert_at_rank (keys : List ℕ) (x : ℕ) (hs : keys.Pairwise (· < ·)) (hx : x ∉ keys) :
    let i := keyRank keys.toFinset x
    let lo := keys.take i
    let hi := keys.drop i
    lo ++ hi = keys ∧ lo.length = i ∧ (lo ++ x :: hi).Pairwise (· < ·) ∧
      (lo ++ x :: hi).toFinset = insert x keys.toFinset := by
  classical
  intro i lo hi
  let left := keys.takeWhile (fun k => decide (k < x))
  let right := keys.dropWhile (fun k => decide (k < x))
  have hsorted : keys.Pairwise (· ≤ ·) := hs.imp (fun h => h.le)
  have hfilter : left = keys.filter (fun k => decide (k < x)) :=
    takeWhile_lt_filter x keys hsorted
  have hcat : left ++ right = keys := List.takeWhile_append_dropWhile
  have hdup : keys.Nodup := hs.imp (fun h => h.ne)
  have hfdup : (keys.filter (fun k => decide (k < x))).Nodup := hdup.filter _
  have hlen : left.length = i := by
    unfold i keyRank
    have he : (keys.toFinset.filter (· < x)) = (keys.filter (fun k => decide (k < x))).toFinset := by
      ext k
      simp
    rw [hfilter, he]
    exact (List.toFinset_card_of_nodup hfdup).symm
  have hlo : lo = left := by
    dsimp only [lo]
    rw [← hlen, ← hcat, List.take_left]
  have hhi : hi = right := by
    dsimp only [hi]
    rw [← hlen, ← hcat, List.drop_left]
  rw [hlo, hhi]
  refine ⟨hcat, hlen, ?_, ?_⟩
  · have hpair : (left ++ right).Pairwise (· < ·) := hcat ▸ hs
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp hpair
    have hlt (y : ℕ) (hy : y ∈ left) : y < x := by
      rw [hfilter, List.mem_filter] at hy
      exact of_decide_eq_true hy.2
    have hgt (y : ℕ) (hy : y ∈ right) : x < y := by
      have hmem : y ∈ keys := hcat ▸ List.mem_append_right left hy
      have hne : x ≠ y := fun h => hx (h.symm ▸ hmem)
      exact lt_of_le_of_ne (dropWhile_ge_query keys x hs y hy) hne
    refine List.pairwise_append.mpr ⟨hl, List.pairwise_cons.mpr ⟨hgt, hr⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hlt a ha
    · exact hcross a ha b hb
  · ext y
    rw [List.mem_toFinset, Finset.mem_insert, List.mem_toFinset, ← hcat]
    simp only [List.mem_append, List.mem_cons]
    tauto

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

theorem ProjectionLayout.Complete.fresh {L : ProjectionLayout} (h : L.Complete) {p : ℕ}
    (hp : L.mask.testBit p = false) : p ∉ L.positions := fun hm => by
  have he := (h.bits p).mp hm
  rw [hp] at he
  contradiction

/-- If the mask already contains the new branch bit, its strict rank is
exactly the column index used by the row insertion routine. -/
theorem ProjectionLayout.Complete.existing_column {L : ProjectionLayout} (h : L.Complete) {p : ℕ}
    (hp : L.mask.testBit p = true) :
    L.positions[(L.positions.filter (fun q => decide (q < p))).length]? = some p := by
  classical
  let xs := L.positions
  have hmem : p ∈ xs := (h.bits p).mpr hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨hsize, hvalue⟩ := List.getElem?_eq_some_iff.mp hi
  have he : (xs.filter (fun q => decide (q < p))).toFinset = xs.toFinset.filter (· < p) := by
    ext j
    simp
  have hn : xs.Nodup := h.sorted.imp (fun he => he.ne)
  have hF : (xs.filter (fun q => decide (q < p))).Nodup := hn.filter _
  have hRank : (xs.filter (fun q => decide (q < p))).length = FusionTrie.keyRank xs.toFinset p := by
    rw [← List.toFinset_card_of_nodup hF, he]
    rfl
  have hiRank : FusionTrie.keyRank xs.toFinset p = i := by
    rw [← hvalue]
    exact FusionTrie.strict_rank_at_row xs h.sorted i hsize
  change xs[(xs.filter (fun q => decide (q < p))).length]? = _
  rw [hRank, hiRank]
  exact hi

/-- Setting a previously absent significance bit and inserting the raw
position at its strict rank keeps the complete ordered list invariant. -/
theorem ProjectionLayout.Complete.reset_add {L : ProjectionLayout} (h : L.Complete) (p s : ℕ)
    (hp : L.mask.testBit p = false) :
    ((L.reset p s).addPosition p).Complete := by
  have hNew := FusionTrie.sorted_key_insert_at_rank L.positions p h.sorted (h.fresh hp)
  let i := FusionTrie.keyRank L.positions.toFinset p
  have hx : L.positions.orderedInsert (· ≤ ·) p = L.positions.take i ++ p :: L.positions.drop i := by
    let lo := L.positions.takeWhile (fun q => decide (q < p))
    let hi := L.positions.dropWhile (fun q => decide (q < p))
    have hcat : lo ++ hi = L.positions := List.takeWhile_append_dropWhile
    have hFilter : lo = L.positions.filter (fun q => decide (q < p)) :=
      takeWhile_lt_filter p L.positions (h.sorted.imp (fun he => he.le))
    have hSet : (L.positions.filter (fun q => decide (q < p))).toFinset =
        L.positions.toFinset.filter (· < p) := by
      ext q
      simp
    have hn : (L.positions.filter (fun q => decide (q < p))).Nodup :=
      (h.sorted.imp (fun he => he.ne)).filter _
    have hlen : lo.length = i := by
      rw [hFilter, ← List.toFinset_card_of_nodup hn, hSet]
      rfl
    rw [List.orderedInsert_eq_take_drop (· ≤ ·) p L.positions]
    simp only [Nat.not_le]
    change lo ++ p :: hi = L.positions.take i ++ p :: L.positions.drop i
    rw [← hlen, ← hcat, List.take_left, List.drop_left]
  constructor
  · change (L.positions.orderedInsert (· ≤ ·) p).Pairwise (· < ·)
    rw [hx]
    exact hNew.2.2.1
  · intro q
    change q ∈ L.positions.orderedInsert (· ≤ ·) p ↔ (L.mask ||| 2 ^ p).testBit q = true
    rw [List.mem_orderedInsert (· ≤ ·), Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true]
    simp only [decide_eq_true_eq, h.bits q]
    tauto

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem stageWitnessProjection_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk stageWitnessProjection ω ⟨0, m, .running⟩ 4 =
      ⟨3, (((m.setReg 81 (m.regs 5)).setReg 82 (m.regs 6)).setReg 28 (m.regs 37)), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, stageWitnessProjection, Mem.setReg, Function.update]

private theorem saveWitnessProjection_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveWitnessProjection ω ⟨0, m, .running⟩ 2 = ⟨1, m.setReg 80 (m.regs 0), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveWitnessProjection, Mem.setReg]

private theorem stageSlotSelection_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk stageSlotSelection ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 77 (m.regs 0)).setReg 0 (m.regs 69), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, stageSlotSelection, Mem.setReg, Function.update]

private theorem saveSelectedSlot_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveSelectedSlot ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 62 (m.regs 1)).setReg 69 (m.regs 0), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveSelectedSlot, Mem.setReg, Function.update]

attribute [local irreducible] run

/-- Inputs immediately after insertion nomination. The original projection
descriptor is still in place, and the chosen matched key is in register 37. -/
structure ExistingPlacementReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys : List ℕ) (query first rowWidth slotWidth posWidth witness rank mask : ℕ) : Prop where
  projection : ProjectionReady (m.setReg 28 (.word (BitVec.ofNat w first))) L first
  positions : PositionRankReady m L.positions posWidth
  rows : WordBundle m 21 (fixedMatchWords keys L.positions rowWidth)
  ret : m.regs 32 ≠ .word 0
  slotWidthWord : m.regs 59 = .word (BitVec.ofNat w slotWidth)
  firstKey : m.regs 37 = .word (BitVec.ofNat w first)
  witnessIndex : m.regs 38 = .word (BitVec.ofNat w witness)
  insertionRank : m.regs 39 = .word (BitVec.ofNat w rank)
  pivot : m.regs 35 = .word (BitVec.ofNat w (branchBit query first))
  newDirection : m.regs 5 = .word (BitVec.ofNat w
    (if query.testBit (branchBit query first) then 1 else 0))
  oldDirection : m.regs 6 = .word (BitVec.ofNat w
    (if first.testBit (branchBit query first) then 1 else 0))
  freeMask : m.regs 69 = .word (BitVec.ofNat w mask)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem selectExistingPlacement_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys ls hs : List ℕ)
    (query first r s posWidth witness rank capacity mask : ℕ)
    (hV : L.Valid w) (hFull : L.Complete)
    (h : ExistingPlacementReady m L keys query first r s posWidth witness rank mask)
    (hPresent : L.mask.testBit (branchBit query first) = true)
    (hpw : 0 < posWidth) (hPw : posWidth ≤ w) (hPf : posWidth * L.positions.length ≤ w)
    (hp : ∀ p ∈ L.positions, p < 2 ^ (posWidth - 1))
    (hCap : capacity ≤ w) (hSlots : SlotAvailability capacity mask (ls ++ hs)) (hRoom : (ls ++ hs).length < capacity) :
    let col := (L.positions.filter (fun p => decide (p < branchBit query first))).length
    let out := run junk selectExistingPlacement ω ⟨0, m, .running⟩ 76
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      RowRuntimeInputs out.mem keys L.positions L.positions query first r s col witness rank ∧
      ∃ slot next, slot < capacity ∧ slot ∉ ls ++ hs ∧ out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
        out.mem.regs 69 = .word (BitVec.ofNat w next) ∧ SlotAvailability capacity next (ls ++ slot :: hs) := by
  intro col out
  let W := BitVec.ofNat w
  let p := branchBit query first
  have hpMem : p ∈ L.positions := (hFull.bits p).mpr hPresent
  let a := run junk stageWitnessProjection ω ⟨0, m, .running⟩ 4
  have ha : a = ⟨3, (((m.setReg 81 (m.regs 5)).setReg 82 (m.regs 6)).setReg 28 (m.regs 37)), .halted⟩ :=
    stageWitnessProjection_state junk ω m
  have aKeep (j : ℕ) (h28 : j ≠ 28) (h81 : j ≠ 81) (h82 : j ≠ 82) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update, h28, h81, h82]
  have aProj : ProjectionReady a.mem L first := by
    constructor
    · intro i hi
      have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [aKeep _ (by omega) (by omega) (by omega)]
      simpa [Mem.setReg, Function.update, show 10 + i ≠ 28 by omega] using h.projection.first i hi
    · intro i hi
      have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [aKeep _ (by omega) (by omega) (by omega)]
      simpa [Mem.setReg, Function.update, show 15 + i ≠ 28 by omega] using h.projection.second i hi
    · rw [aKeep _ (by decide) (by decide) (by decide)]
      simpa [Mem.setReg, Function.update] using h.projection.mask
    · rw [ha]
      simpa [Mem.setReg, Function.update] using h.firstKey
    · rw [aKeep _ (by decide) (by decide) (by decide)]
      simpa [Mem.setReg, Function.update] using h.projection.ret
  let b := run junk projectKey ω ⟨0, a.mem, .running⟩ 34
  obtain ⟨bH, bProject, bHeap, bNext, bCoin⟩ := projectKey_correct junk ω a.mem L first hV aProj
  have bKeep j (hj : 10 ≤ j) : b.mem.regs j = a.mem.regs j :=
    run_preserves_high junk ω projectKey_low ⟨0, a.mem, .running⟩ 34 j hj
  let c := run junk saveWitnessProjection ω ⟨0, b.mem, .running⟩ 2
  have hc : c = ⟨1, b.mem.setReg 80 (b.mem.regs 0), .halted⟩ := saveWitnessProjection_state junk ω b.mem
  have cKeep j (hj : j ≠ 80) : c.mem.regs j = b.mem.regs j := by
    rw [hc]; simp [Mem.setReg, Function.update, hj]
  have cRead j (hj : 10 ≤ j) (h28 : j ≠ 28) (h80 : j ≠ 80) (h81 : j ≠ 81) (h82 : j ≠ 82) :
      c.mem.regs j = m.regs j := (cKeep j h80).trans ((bKeep j hj).trans (aKeep j h28 h81 h82))
  have cReady : PositionRankReady c.mem L.positions posWidth := by
    constructor
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.positions.positionsWord
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.positions.repeatWord
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.positions.guardWord
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.positions.fieldWidth
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.positions.ret
  let d := run junk (rankRawPositions 35) ω ⟨0, c.mem, .running⟩ 20
  obtain ⟨dH, dCol, dHeap, dNext, dCoin⟩ :=
    rankRawPositions_correct junk ω c.mem L.positions posWidth p 35 cReady
      ((cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.pivot)
      hpw hPw hPf (hp _ hpMem) hp (hFull.sorted.imp (fun he => he.le))
  have dKeep j (hj : 10 ≤ j) : d.mem.regs j = c.mem.regs j :=
    run_preserves_high junk ω (show writesBelow (rankRawPositions 35) 10 = true by decide)
      ⟨0, c.mem, .running⟩ 20 j hj
  let e := run junk stageSlotSelection ω ⟨0, d.mem, .running⟩ 3
  have he : e = ⟨2, (d.mem.setReg 77 (d.mem.regs 0)).setReg 0 (d.mem.regs 69), .halted⟩ :=
    stageSlotSelection_state junk ω d.mem
  have emask : e.mem.regs 0 = .word (W mask) := by
    rw [he]
    simpa [Mem.setReg, Function.update] using
      ((dKeep 69 (by decide)).trans (cRead 69 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h.freeMask
  let f := run junk takeFusionSlot ω ⟨0, e.mem, .running⟩ 9
  obtain ⟨fH, fHeap, fNext, fCoin, fChoice⟩ :=
    takeFusionSlot_correct junk ω e.mem capacity mask ls hs hCap hSlots emask
  obtain ⟨slot, next, hSlot, hFresh, _, fSlot, fMask, hNew⟩ :=
    fChoice.resolve_left (fun he => (hSlots.nonzero_of_room hRoom) he.1)
  have fKeep j (hj : 10 ≤ j) : f.mem.regs j = e.mem.regs j :=
    run_preserves_high junk ω (show writesBelow takeFusionSlot 10 = true by decide) ⟨0, e.mem, .running⟩ 9 j hj
  let g := run junk saveSelectedSlot ω ⟨0, f.mem, .running⟩ 3
  have hg : g = ⟨2, (f.mem.setReg 62 (f.mem.regs 1)).setReg 69 (f.mem.regs 0), .halted⟩ :=
    saveSelectedSlot_state junk ω f.mem
  have gKeep j (hj : 10 ≤ j) (h62 : j ≠ 62) (h69 : j ≠ 69) : g.mem.regs j = e.mem.regs j := by
    rw [hg]
    simpa [Mem.setReg, Function.update, h62, h69] using fKeep j hj
  have gToC j (hj : 10 ≤ j) (h62 : j ≠ 62) (h69 : j ≠ 69) (h77 : j ≠ 77) :
      g.mem.regs j = c.mem.regs j := by
    rw [gKeep j hj h62 h69, he]
    simpa [Mem.setReg, Function.update, h77, show j ≠ 0 by omega] using dKeep j hj
  have gReady : RowRuntimeInputs g.mem keys L.positions L.positions query first r s col witness rank := by
    constructor
    · intro j hj
      have h5 : j < 5 := by simpa [fixedMatchWords] using hj
      rw [gToC _ (by omega) (by omega) (by omega) (by omega), cRead _ (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      exact h.rows j hj
    · rw [gToC _ (by decide) (by decide) (by decide) (by decide),
        cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.witnessIndex
    · rw [gToC _ (by decide) (by decide) (by decide) (by decide),
        cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.insertionRank
    · rw [gToC _ (by decide) (by decide) (by decide) (by decide),
        cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.slotWidthWord
    · rw [gKeep _ (by decide) (by decide) (by decide), he]
      simpa [Mem.setReg, Function.update] using dCol
    · rw [gToC _ (by decide) (by decide) (by decide) (by decide), hc]
      simpa [Mem.setReg, Function.update] using bProject
    · rw [gToC _ (by decide) (by decide) (by decide) (by decide), cKeep _ (by decide),
        bKeep _ (by decide), ha]
      simpa [Mem.setReg, Function.update] using h.newDirection
    · rw [gToC _ (by decide) (by decide) (by decide) (by decide), cKeep _ (by decide),
        bKeep _ (by decide), ha]
      simpa [Mem.setReg, Function.update] using h.oldDirection
    · rw [gToC _ (by decide) (by decide) (by decide) (by decide),
        cRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.ret
  have gSlot : g.mem.regs 62 = .word (W slot) := by rw [hg]; simpa [Mem.setReg, Function.update] using fSlot
  have gMask : g.mem.regs 69 = .word (W next) := by rw [hg]; simpa [Mem.setReg, Function.update] using fMask
  have aRet : a.mem.regs 68 ≠ .word 0 := by rw [aKeep _ (by decide) (by decide) (by decide)]; exact h.positions.ret
  have bRet : b.mem.regs 68 ≠ .word 0 := by rw [bKeep _ (by decide)]; exact aRet
  have dRet : d.mem.regs 68 ≠ .word 0 := by rw [dKeep _ (by decide)]; exact cReady.ret
  have eRet : e.mem.regs 68 ≠ .word 0 := by rw [he]; simpa [Mem.setReg, Function.update] using dRet
  have fRet : f.mem.regs 68 ≠ .word 0 := by rw [fKeep _ (by decide)]; exact eRet
  have trace : FragmentSequenceTrace junk ω 68 existingPlacementStages 75 m g.mem :=
    .consChecked (by decide) (by decide) h.positions.ret (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc)
          (.consChecked (by decide) (by decide) cReady.ret dH
            (.consChecked (by decide) (by decide) dRet (congrArg Config.status he)
              (.consChecked (by decide) (by decide) eRet fH
                (.consChecked (by decide) (by decide) fRet (congrArg Config.status hg) (.nil _)))))))
  have hOut : out = ⟨(linkSequence 68 0 existingPlacementStages).length, g.mem, .halted⟩ :=
    trace.halt junk ω 68
  rw [hOut]
  have hg' : g.mem.heap = f.mem.heap ∧ g.mem.next = f.mem.next ∧ g.mem.coin = f.mem.coin := by rw [hg]; exact ⟨rfl, rfl, rfl⟩
  have he' : e.mem.heap = d.mem.heap ∧ e.mem.next = d.mem.next ∧ e.mem.coin = d.mem.coin := by rw [he]; exact ⟨rfl, rfl, rfl⟩
  have hc' : c.mem.heap = b.mem.heap ∧ c.mem.next = b.mem.next ∧ c.mem.coin = b.mem.coin := by rw [hc]; exact ⟨rfl, rfl, rfl⟩
  have ha' : a.mem.heap = m.heap ∧ a.mem.next = m.next ∧ a.mem.coin = m.coin := by rw [ha]; exact ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, hg'.1.trans (fHeap.trans (he'.1.trans (dHeap.trans (hc'.1.trans (bHeap.trans ha'.1))))),
    hg'.2.1.trans (fNext.trans (he'.2.1.trans (dNext.trans (hc'.2.1.trans (bNext.trans ha'.2.1))))),
    hg'.2.2.trans (fCoin.trans (he'.2.2.trans (dCoin.trans (hc'.2.2.trans (bCoin.trans ha'.2.2))))),
    gReady, slot, next, hSlot, hFresh, gSlot, gMask, hNew⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Header fields that remain fixed in the branch where insertion reuses
an existing significant column. The pointer and the old slot word are
also saved for the later writeback. -/
structure CapturedInsertHeader {w : ℕ} (m : Mem w) (L : ProjectionLayout) (slots : List ℕ)
    (addr keyAddr query s : ℕ) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)
  keyPointer : m.regs 57 = .ptr keyAddr
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  nodePointer : m.regs 60 = .ptr addr
  key : m.regs 61 = .word (BitVec.ofNat w query)
  slotsWord : m.regs 64 = .word (BitVec.ofNat w (pack s slots))
  rowReturn : m.regs 32 ≠ .word 0
  outerReturn : m.regs 68 ≠ .word 0

private def capturedInsertHeaderMem {w : ℕ} (m : Mem w) (L : ProjectionLayout) (slots : List ℕ)
    (addr keyAddr query s : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := m.putWords 40 (L.firstWords ++ L.secondWords)
  let b := (((a.setReg 56 (.word (W L.mask))).setReg 57 (.ptr keyAddr)).setReg 59 (.word (W s))).setReg 60 (.ptr addr)
  let c := (b.setReg 61 (.word (W query))).setReg 64 (.word (W (pack s slots)))
  (c.setReg 32 (.word 1)).setReg 68 (.word 1)

private theorem captureExistingInsertHeader_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr query r s : ℕ)
    (h : SlottedLookupReady m L keys slots keyAddr r s query) (hptr : m.regs 8 = .ptr addr) :
    run junk captureExistingInsertHeader ω ⟨0, m, .running⟩ 20 =
      ⟨19, capturedInsertHeaderMem m L slots addr keyAddr query s, .halted⟩ := by
  have h0 := h.project.first 0 (by simp [ProjectionLayout.firstWords])
  have h1 := h.project.first 1 (by simp [ProjectionLayout.firstWords])
  have h2 := h.project.first 2 (by simp [ProjectionLayout.firstWords])
  have h3 := h.project.first 3 (by simp [ProjectionLayout.firstWords])
  have h4 := h.project.first 4 (by simp [ProjectionLayout.firstWords])
  have h5 := h.project.second 0 (by simp [ProjectionLayout.secondWords])
  have h6 := h.project.second 1 (by simp [ProjectionLayout.secondWords])
  have h7 := h.project.second 2 (by simp [ProjectionLayout.secondWords])
  have h8 := h.project.second 3 (by simp [ProjectionLayout.secondWords])
  have h9 := h.project.second 4 (by simp [ProjectionLayout.secondWords])
  have h10 := h.project.second 5 (by simp [ProjectionLayout.secondWords])
  simp [ProjectionLayout.firstWords, ProjectionLayout.secondWords] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp [run, Function.iterate_succ_apply', step, captureExistingInsertHeader, capturedInsertHeaderMem,
    Mem.setReg, Function.update, Mem.putWords, ProjectionLayout.firstWords, ProjectionLayout.secondWords,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h.project.mask, h.project.input,
    h.keyPointer, h.slotWidth, h.slotWord, hptr]

attribute [local irreducible] run

theorem captureExistingInsertHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ) (addr keyAddr query r s : ℕ)
    (hw : 0 < w) (h : SlottedLookupReady m L keys slots keyAddr r s query) (hptr : m.regs 8 = .ptr addr) :
    let out := run junk captureExistingInsertHeader ω ⟨0, m, .running⟩ 20
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      CapturedInsertHeader out.mem L slots addr keyAddr query s ∧
      (∀ i, i < 32 ∨ i = 33 ∨ i = 34 ∨ (69 ≤ i ∧ i ≤ 73) ∨ 83 ≤ i → out.mem.regs i = m.regs i) := by
  intro out
  let a := m.putWords 40 (L.firstWords ++ L.secondWords)
  let c := capturedInsertHeaderMem m L slots addr keyAddr query s
  have hOut : out = ⟨19, c, .halted⟩ := captureExistingInsertHeader_state junk ω m L keys slots addr keyAddr query r s h hptr
  have hLen : (L.firstWords ++ L.secondWords).length = 11 := by simp [ProjectionLayout.firstWords, ProjectionLayout.secondWords]
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] at h
    exact Nat.one_ne_zero h
  have hcKeep i (hi : i ≤ 50) (h32 : i ≠ 32) : c.regs i = a.regs i := by
    simp [c, a, capturedInsertHeaderMem, Mem.setReg, Function.update, h32, show i ≠ 56 by omega,
      show i ≠ 57 by omega, show i ≠ 59 by omega, show i ≠ 60 by omega, show i ≠ 61 by omega,
      show i ≠ 64 by omega, show i ≠ 68 by omega]
  have hfirst : WordBundle c 40 L.firstWords := by
    intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [hcKeep _ (by omega) (by omega)]
    have hey := Mem.putWords_at m 40 (L.firstWords ++ L.secondWords) i (by omega)
    simpa only [List.getElem_append_left hi, a] using hey
  have hsecond : WordBundle c 45 L.secondWords := by
    intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    have h5 : L.firstWords.length = 5 := by simp [ProjectionLayout.firstWords]
    rw [hcKeep _ (by omega) (by omega), show 45 + i = 40 + (5 + i) by omega]
    have hey := Mem.putWords_at m 40 (L.firstWords ++ L.secondWords) (5 + i) (by omega)
    rw [List.getElem_append_right (by omega)] at hey
    simpa only [h5, show 5 + i - 5 = i by omega, a] using hey
  rw [hOut]
  refine ⟨rfl, by simp [c, capturedInsertHeaderMem, Mem.setReg],
    by simp [c, capturedInsertHeaderMem, Mem.setReg], by simp [c, capturedInsertHeaderMem, Mem.setReg],
    ⟨hfirst, hsecond, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try (simp [c, capturedInsertHeaderMem, Mem.setReg, Function.update, hw.ne']; done)
  intro i hi
  have ha : i < 40 ∨ 40 + (L.firstWords ++ L.secondWords).length ≤ i := by omega
  change c.regs i = m.regs i
  have hc : c.regs i = a.regs i := by
    simp [c, a, capturedInsertHeaderMem, Mem.setReg, Function.update, show i ≠ 32 by omega,
      show i ≠ 56 by omega, show i ≠ 57 by omega, show i ≠ 59 by omega, show i ≠ 60 by omega,
      show i ≠ 61 by omega, show i ≠ 64 by omega, show i ≠ 68 by omega]
  exact hc.trans (Mem.putWords_outside m 40 _ _ ha)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def loadedNominationWrites : List ℕ := List.range 10 ++ [27, 28, 35, 36, 37, 38, 39]

private theorem CapturedInsertHeader.afterNomination {w : ℕ} {m b : Mem w} {L : ProjectionLayout}
    {slots : List ℕ} {addr keyAddr query s : ℕ}
    (h : CapturedInsertHeader m L slots addr keyAddr query s)
    (he : ∀ j, j = 32 ∨ j = 68 ∨ (40 ≤ j ∧ j ≤ 61) ∨ j = 64 → b.regs j = m.regs j) :
    CapturedInsertHeader b L slots addr keyAddr query s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [he _ (by omega)]; exact h.first i hi
  · intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [he _ (by omega)]; exact h.second i hi
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.keyPointer
  · rw [he _ (by decide)]; exact h.slotWidth
  · rw [he _ (by decide)]; exact h.nodePointer
  · rw [he _ (by decide)]; exact h.key
  · rw [he _ (by decide)]; exact h.slotsWord
  · rw [he _ (by decide)]; exact h.rowReturn
  · rw [he _ (by decide)]; exact h.outerReturn

attribute [local irreducible] run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Share capture of the old node and nomination of the matched key and
strict insertion rank between the two insertion branches. Register 7
contains the actual significance test for the chosen discrepancy. -/
theorem loadedInsertNomination_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (keys slots : List ℕ)
    (addr keyAddr query r s posWidth mask : ℕ)
    (hw : 0 < w) (hV : L.Valid w)
    (hready : SlottedLookupReady m L keys slots keyAddr r s query)
    (hptr : m.regs 8 = .ptr addr) (hquery : query < 2 ^ w)
    (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·)) (hcover : Covers keys.toFinset L.positions)
    (hrowWidth : L.positions.length < r) (hrw : r ≤ w) (hRold : r * keys.length ≤ w)
    (hsw : 0 < s) (hSold : s * slots.length ≤ w) (hS : ∀ i ∈ slots, i < 2 ^ s)
    (hPos : PositionRankReady (m.setReg 68 (.word 1)) L.positions posWidth)
    (hMask : m.regs 69 = .word (BitVec.ofNat w mask)) (hRet : m.regs 83 ≠ .word 0) :
    ∃ b, FragmentSequenceTrace junk ω 83 loadedInsertNominationStages 248 m b ∧
      b.heap = m.heap ∧ b.next = m.next ∧ b.coin = m.coin ∧
      (∀ j, 83 ≤ j → b.regs j = m.regs j) ∧
      CapturedInsertHeader b L slots addr keyAddr query s ∧
      ∃ (i : ℕ) (hi : i < keys.length), Matches keys.toFinset query keys[i] ∧
        ExistingPlacementReady b L keys query keys[i] r s posWidth i (keyRank keys.toFinset query) mask ∧
        b.regs 7 = .word (BitVec.ofNat w (if L.mask.testBit (branchBit query keys[i]) then 1 else 0)) := by
  let W := BitVec.ofNat w
  let a := run junk captureExistingInsertHeader ω ⟨0, m, .running⟩ 20
  obtain ⟨aH, aHeap, aNext, aCoin, aCap, aKeep⟩ :=
    captureExistingInsertHeader_correct junk ω m L keys slots addr keyAddr query r s hw hready hptr
  have aReady : SlottedLookupReady a.mem L keys slots keyAddr r s query := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hready.keyBlock.copy aHeap⟩
    · intro j hj
      have hn : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [aKeep _ (by omega)]; exact hready.project.first j hj
    · intro j hj
      have hn : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [aKeep _ (by omega)]; exact hready.project.second j hj
    · rw [aKeep _ (by decide)]; exact hready.project.mask
    · rw [aKeep _ (by decide)]; exact hready.project.input
    · rw [aKeep _ (by decide)]; exact hready.project.ret
    · intro j hj
      have hn : j < 5 := by simpa [fixedMatchWords] using hj
      rw [aKeep _ (by omega)]; exact hready.rows j hj
    · rw [aKeep _ (by decide)]; exact hready.keyPointer
    · rw [aKeep _ (by decide)]; exact hready.outerReturn
    · rw [aKeep _ (by decide)]; exact hready.slotWord
    · rw [aKeep _ (by decide)]; exact hready.slotWidth
  let b := run junk nominateFusionInsertion ω ⟨0, a.mem, .running⟩ 228
  obtain ⟨bH, bHeap, bNext, bCoin, i, hi, hMatch, bP, _, bFirst, bI, bRank, bNew, bOld, bFlag⟩ :=
    nominateFusionInsertion_correct junk ω a.mem L keys slots keyAddr r s query hV aReady hquery hne
      hsort hcover hrowWidth hrw hRold hsw hSold hS
  let first := keys[i]
  have bKeep j (hj : j ∉ loadedNominationWrites) : b.mem.regs j = a.mem.regs j :=
    run_preserves_outside junk ω (show writesAmong nominateFusionInsertion loadedNominationWrites = true by decide)
      ⟨0, a.mem, .running⟩ 228 j hj
  have bProj : ProjectionReady (b.mem.setReg 28 (.word (W first))) L first := by
    constructor
    · intro j hj
      have hn : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      simp only [Mem.setReg, Function.update_of_ne (show 10 + j ≠ 28 by omega)]
      rw [bKeep _ (by simp [loadedNominationWrites]; omega)]
      exact aReady.project.first j hj
    · intro j hj
      have hn : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      simp only [Mem.setReg, Function.update_of_ne (show 15 + j ≠ 28 by omega)]
      rw [bKeep _ (by simp [loadedNominationWrites]; omega)]
      exact aReady.project.second j hj
    · simpa [Mem.setReg, Function.update, bKeep 26 (by decide)] using aReady.project.mask
    · simp [Mem.setReg, W]
    · simpa [Mem.setReg, Function.update, bKeep 30 (by decide)] using aReady.project.ret
  have bPos : PositionRankReady b.mem L.positions posWidth := by
    constructor
    · rw [bKeep _ (by decide), aKeep _ (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.positionsWord
    · rw [bKeep _ (by decide), aKeep _ (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.repeatWord
    · rw [bKeep _ (by decide), aKeep _ (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.guardWord
    · rw [bKeep _ (by decide), aKeep _ (by decide)]
      simpa [Mem.setReg, Function.update] using hPos.fieldWidth
    · rw [bKeep _ (by decide)]
      exact aCap.outerReturn
  have bInputs : ExistingPlacementReady b.mem L keys query first r s posWidth i (keyRank keys.toFinset query) mask := by
    refine ⟨bProj, bPos, ?_, ?_, ?_, bFirst, bI, bRank, bP, bNew, bOld, ?_⟩
    · intro j hj
      have hn : j < 5 := by simpa [fixedMatchWords] using hj
      rw [bKeep _ (by simp [loadedNominationWrites]; omega)]
      exact aReady.rows j hj
    · rw [bKeep _ (by decide)]; exact aCap.rowReturn
    · rw [bKeep _ (by decide)]; exact aCap.slotWidth
    · rw [bKeep _ (by decide), aKeep _ (by decide)]; exact hMask
  have aRet : a.mem.regs 83 ≠ .word 0 := (aKeep 83 (by decide)).symm ▸ hRet
  have trace : FragmentSequenceTrace junk ω 83 loadedInsertNominationStages 248 m b.mem :=
    .consChecked (by decide) (by decide) hRet aH
      (.consChecked (by decide) (by decide) aRet bH (.nil _))
  have bCap := aCap.afterNomination (b := b.mem) (fun j hj => bKeep j (by simp [loadedNominationWrites]; omega))
  exact ⟨b.mem, trace, bHeap.trans aHeap, bNext.trans aNext, bCoin.trans aCoin, fun j hj =>
    (bKeep j (by simp [loadedNominationWrites]; omega)).trans (aKeep j (by omega)),
    bCap, i, hi, hMatch, bInputs, bFlag⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def placementWrites : List ℕ := List.range 10 ++ [28, 62, 69, 77, 80, 81, 82]
private def rowRuntimeWrites : List ℕ := [7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 63, 65, 66, 67]

def insertExistingTail : Program := linkSequence 83 0 insertExistingTailStages ++ [.halt]

private theorem CapturedInsertHeader.copy {w : ℕ} {m b : Mem w} {L : ProjectionLayout}
    {slots : List ℕ} {addr keyAddr query s : ℕ}
    (h : CapturedInsertHeader m L slots addr keyAddr query s)
    (he : ∀ j, j = 32 ∨ j = 68 ∨ (40 ≤ j ∧ j ≤ 61) ∨ j = 64 → b.regs j = m.regs j) :
    CapturedInsertHeader b L slots addr keyAddr query s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [he _ (by omega)]; exact h.first i hi
  · intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [he _ (by omega)]; exact h.second i hi
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.keyPointer
  · rw [he _ (by decide)]; exact h.slotWidth
  · rw [he _ (by decide)]; exact h.nodePointer
  · rw [he _ (by decide)]; exact h.key
  · rw [he _ (by decide)]; exact h.slotsWord
  · rw [he _ (by decide)]; exact h.rowReturn
  · rw [he _ (by decide)]; exact h.outerReturn

attribute [local irreducible] run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
/-- Verify the existing-column suffix from the captured old node and
the machine's nominated witness and strict rank. -/
theorem insertExistingTail_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head block : Block w) (keys slots : List ℕ)
    (addr keyAddr query r s posWidth cap mask : ℕ)
    (i : ℕ) (hi : i < keys.length) (hMatch : Matches keys.toFinset query keys[i])
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hheadOwn : head.callerOwned = false) (hDistinct : keyAddr ≠ addr)
    (hblock : m.heap keyAddr = some block) (hsize : cap ≤ block.size)
    (hCaptured : CapturedInsertHeader m L slots addr keyAddr query s)
    (hInputs : ExistingPlacementReady m L keys query keys[i] r s posWidth i (keyRank keys.toFinset query) mask)
    (hquery : query < 2 ^ w) (hfresh : query ∉ keys.toFinset)
    (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·)) (hcover : Covers keys.toFinset L.positions)
    (hPres : L.mask.testBit (branchBit query keys[i]) = true)
    (hrowWidth : L.positions.length < r) (hRowFit : r * (keys.length + 1) ≤ w)
    (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hPosWidth : 0 < posWidth) (hPosWord : posWidth ≤ w) (hPosFit : posWidth * L.positions.length ≤ w)
    (hPosBound : ∀ p ∈ L.positions, p < 2 ^ (posWidth - 1))
    (hAvail : SlotAvailability cap mask slots) (hRoom : slots.length < cap) (hCap : cap ≤ w)
    (hCapSlot : cap ≤ 2 ^ s) (hret : m.regs 83 ≠ .word 0) :
    let qrank := keyRank keys.toFinset query
    let newKeys := keys.take qrank ++ query :: keys.drop qrank
    ∃ out, FragmentSequenceTrace junk ω 83 insertExistingTailStages 275 m out ∧
      out.next = m.next ∧ out.coin = m.coin ∧ out.space = m.space ∧
      blockSizes out = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.heap j = m.heap j) ∧
      ∃ slot next newHead, slot < cap ∧ slot ∉ slots ∧
        out.regs 62 = .word (BitVec.ofNat w slot) ∧
        out.regs 69 = .word (BitVec.ofNat w next) ∧
        SlotAvailability cap next (slots.take qrank ++ slot :: slots.drop qrank) ∧
        SlottedHeapNode out addr keyAddr L newKeys (slots.take qrank ++ slot :: slots.drop qrank) r s newHead ∧
        HeaderTailFrame head newHead := by
  intro qrank newKeys
  let W := BitVec.ofNat w
  let lk := keys.take qrank
  let hk := keys.drop qrank
  let ls := slots.take qrank
  let hs := slots.drop qrank
  have hNo : query ∉ keys := fun hh => hfresh (List.mem_toFinset.mpr hh)
  obtain ⟨hKeySplit, hRank, _, _⟩ := sorted_key_insert_at_rank keys query hsort hNo
  have hKeySplit' : lk ++ hk = keys := hKeySplit
  change lk.length = qrank at hRank
  have hSlotSplit : ls ++ hs = slots := List.take_append_drop qrank slots
  have hAlign : ls.length = lk.length := by
    simp only [ls, lk, List.length_take, hnode.keyBlock.length_eq]
  have hN : (lk ++ query :: hk).length = keys.length + 1 := by
    have he := congrArg List.length hKeySplit'
    simp only [List.length_append] at he ⊢
    simp only [List.length_cons]
    omega
  have hS : ∀ i ∈ slots, i < 2 ^ s := fun i hi => (hAvail.liveFits i hi).trans_le hCapSlot
  have rh : 0 < r := by omega
  have hRold : r * keys.length ≤ w := by rw [Nat.mul_succ] at hRowFit; omega
  let first := keys[i]
  let p := branchBit query first
  let col := (L.positions.filter (fun q => decide (q < p))).length
  have hColAt : L.positions[col]? = some p := hComplete.existing_column hPres
  have hcol : col < r := (List.getElem?_eq_some_iff.mp hColAt).1.trans hrowWidth
  let c := run junk selectExistingPlacement ω ⟨0, m, .running⟩ 76
  have hAvail' : SlotAvailability cap mask (ls ++ hs) := by rw [hSlotSplit]; exact hAvail
  have hRoom' : (ls ++ hs).length < cap := by rw [hSlotSplit]; exact hRoom
  obtain ⟨cH, cHeap, cNext, cCoin, cInputs, slot, next, cSlot', cFresh, cSlot, cMask, cAvail⟩ :=
    selectExistingPlacement_correct junk ω m L keys ls hs query first r s posWidth i qrank cap mask
      hV hComplete hInputs hPres hPosWidth hPosWord hPosFit hPosBound hCap hAvail' hRoom'
  have cKeep j (hj : j ∉ placementWrites) : c.mem.regs j = m.regs j :=
    run_preserves_outside junk ω (show writesAmong selectExistingPlacement placementWrites = true by decide)
      ⟨0, m, .running⟩ 76 j hj
  let d := run junk prepareRuntimeRowInsert ω ⟨0, c.mem, .running⟩ 21
  obtain ⟨dH, dHeap, dNext, dCoin, dRows, dOffset, dRuntime⟩ :=
    prepareRuntimeRowInsert_correct junk ω c.mem keys L.positions L.positions query first r s col i qrank
      cInputs hne hcol hRold
  have dKeep j (hj : j ∉ rowRuntimeWrites) : d.mem.regs j = c.mem.regs j :=
    run_preserves_outside junk ω (show writesAmong prepareRuntimeRowInsert rowRuntimeWrites = true by decide)
      ⟨0, c.mem, .running⟩ 21 j hj
  have dCap : CapturedInsertHeader d.mem L slots addr keyAddr query s := hCaptured.copy (fun j hj => by
    rw [dKeep j (by simp [rowRuntimeWrites]; omega), cKeep j (by simp [placementWrites]; omega)])
  have dSlot : d.mem.regs 62 = .word (W slot) := (dKeep _ (by decide)).trans cSlot
  have dMask : d.mem.regs 69 = .word (W next) := (dKeep _ (by decide)).trans cMask
  have dCount := dRuntime 0 (by simp)
  have dWidth := dRuntime 1 (by simp)
  have dRepeat := dRuntime 2 (by simp)
  simp at dCount dWidth dRepeat
  have hSlotRank : ls.length = qrank := hAlign.trans hRank
  have dPrep : NodeInsertReady d.mem L addr keyAddr query slot r s
      (lk ++ hk).length (s * ls.length) (pack s (ls ++ hs)) := by
    rw [hKeySplit', hSlotSplit, hSlotRank]
    exact ⟨dCap.first, dCap.second, dCap.mask, dCap.keyPointer, dCap.slotWidth, dCap.nodePointer,
      dCap.key, dSlot, dOffset, dCap.slotsWord, dCount, dWidth, dRepeat, dCap.outerReturn⟩
  have dMem : d.mem.heap = m.heap := dHeap.trans cHeap
  have dPlan : PreparedNodeInsert d.mem L lk hk ls hs addr keyAddr query slot r s := by
    refine ⟨hword, ⟨head, (congrFun dMem addr).trans hnode.header, hnode.headerSize, hheadOwn⟩,
      hDistinct, ⟨block, (congrFun dMem keyAddr).trans hblock, cSlot'.trans_le hsize⟩, ?_, hAlign, cFresh,
      hquery, hsw, rh, ?_, ?_, ?_, ?_, cSlot'.trans_le hCapSlot, dPrep, dCap.rowReturn⟩
    · rw [hSlotSplit, hKeySplit']
      exact hnode.keyBlock.copy dMem
    · have hLen : (ls ++ slot :: hs).length = slots.length + 1 := by
        have hm := congrArg List.length hSlotSplit
        simp only [List.length_append] at hm ⊢
        simp only [List.length_cons]
        omega
      rw [hLen]
      exact hSlotFit
    · rw [hN]; exact hRowFit
    · intro j hj
      exact hS j (hSlotSplit ▸ List.mem_append_left _ hj)
    · intro j hj
      exact hS j (hSlotSplit ▸ List.mem_append_right _ hj)
  let e := run junk insertPreparedNodeExistingColumn ω ⟨0, d.mem, .running⟩ 178
  have hSplit : i < (lk ++ hk).length := by rw [hKeySplit']; exact hi
  have hKey : (lk ++ hk)[i] = first := by simp [hKeySplit', first]
  have eSpec : e.status = .halted ∧ e.mem.next = d.mem.next ∧ e.mem.coin = d.mem.coin ∧ e.mem.space = d.mem.space ∧
      blockSizes e.mem = blockSizes d.mem ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → e.mem.heap j = d.mem.heap j) ∧
      e.mem.regs 62 = .word (W slot) ∧
      ∃ B old, SlottedHeapNode e.mem addr keyAddr L (lk ++ query :: hk) (ls ++ slot :: hs) r s B ∧
        d.mem.heap addr = some old ∧ HeaderTailFrame old B := by
    exact insertPreparedNodeExistingColumn_correct junk ω d.mem L lk hk ls hs addr keyAddr query slot r s
      first col i dPlan (by rw [hKeySplit']; exact hMatch) (by rw [hKeySplit']; exact hfresh)
      hSplit hKey (by rw [hKeySplit']; exact hcover) hColAt hComplete.sorted hrowWidth
      (by rw [hKeySplit', hRank]; exact dRows)
  obtain ⟨eH, eNext, eCoin, eSpace, eSizes, eOther, eSelected, B, old, eNode, eOld, eFrame⟩ := eSpec
  have hOld : old = head := Option.some.inj (eOld.symm.trans ((congrFun dMem addr).trans hnode.header))
  subst old
  have eMask : e.mem.regs 69 = .word (W next) :=
    (run_preserves_high junk ω (show writesBelow insertPreparedNodeExistingColumn 69 = true by decide)
      ⟨0, d.mem, .running⟩ 178 69 (by decide)).trans dMask
  have cReturn : c.mem.regs 83 ≠ .word 0 := by rw [cKeep 83 (by decide)]; exact hret
  have dReturn : d.mem.regs 83 ≠ .word 0 := by rw [dKeep 83 (by decide)]; exact cReturn
  have trace : FragmentSequenceTrace junk ω 83 insertExistingTailStages 275 m e.mem :=
    .consChecked (by decide) (by decide) hret cH
      (.consChecked (by decide) (by decide) cReturn dH
        (.consChecked (by decide) (by decide) dReturn eH (.nil _)))
  have dN : d.mem.next = m.next := dNext.trans cNext
  have dC : d.mem.coin = m.coin := dCoin.trans cCoin
  have dSpace : d.mem.space = m.space := by unfold Mem.space; rw [dN, dMem]
  exact ⟨e.mem, trace, eNext.trans dN, eCoin.trans dC, eSpace.trans dSpace, eSizes.trans (blockSizes_congr dMem),
    (fun j ha hk => (eOther j ha hk).trans (congrFun dMem j)),
    slot, next, B, cSlot', (fun hm => cFresh (hSlotSplit.symm ▸ hm)), eSelected, eMask, cAvail, eNode, eFrame⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def loadedInsertionHeader {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := (m.setReg 7 (.word (BitVec.ofNat w 20))).setReg 69 (head.data 20)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 21))).setReg 70 (head.data 21)
  let c := (b.setReg 7 (.word (BitVec.ofNat w 22))).setReg 71 (head.data 22)
  let d := (c.setReg 7 (.word (BitVec.ofNat w 23))).setReg 72 (head.data 23)
  let e := (d.setReg 7 (.word (BitVec.ofNat w 24))).setReg 73 (head.data 24)
  e.setReg 83 (.word 1)

private theorem loadInsertionHeader_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 25 ≤ head.size)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr) :
    run junk loadInsertionHeader ω ⟨0, m, .running⟩ 12 =
      ⟨11, loadedInsertionHeader m head, .halted⟩ := by
  have h25 : 25 ≤ 2 ^ w :=
    (show 25 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (i : ℕ) (hi : i < 25) : (BitVec.ofNat w i).toNat = i := by
    simp [Nat.mod_eq_of_lt (hi.trans_le h25)]
  simp [run, Function.iterate_succ_apply', step, loadInsertionHeader, loadedInsertionHeader,
    Mem.setReg, Function.update, hptr, hh, -BitVec.toNat_ofNat,
    hNat 20 (by decide), hNat 21 (by decide), hNat 22 (by decide), hNat 23 (by decide), hNat 24 (by decide),
    show 20 < head.size by omega, show 21 < head.size by omega, show 22 < head.size by omega,
    show 23 < head.size by omega, show 24 < head.size by omega]

attribute [local irreducible] run

theorem loadInsertionHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (positions : List ℕ) (addr posWidth mask : ℕ) (hw : 5 ≤ w)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr)
    (h : InsertionHeader head positions posWidth mask) :
    let out := run junk loadInsertionHeader ω ⟨0, m, .running⟩ 12
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 69 = .word (BitVec.ofNat w mask) ∧
      PositionRankReady (out.mem.setReg 68 (.word 1)) positions posWidth ∧
      out.mem.regs 83 ≠ .word 0 ∧ (∀ j, j = 8 ∨ (10 ≤ j ∧ j ≤ 34) ∨ 84 ≤ j → out.mem.regs j = m.regs j) := by
  intro out
  have hOut : out = ⟨11, loadedInsertionHeader m head, .halted⟩ :=
    loadInsertionHeader_state junk ω m head addr hw h.size hh hptr
  rw [hOut]
  have hw0 : w ≠ 0 := by omega
  refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.freeMask]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawPositions]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawRepeat]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawGuard]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, h.rawWidth]
  · simp [Mem.setReg, Function.update, hw0]
  · simp [loadedInsertionHeader, Mem.setReg, Function.update, hw0]
  · intro j hj
    simp [loadedInsertionHeader, Mem.setReg, Function.update, show j ≠ 7 by omega,
      show j ≠ 69 by omega, show j ≠ 70 by omega, show j ≠ 71 by omega,
      show j ≠ 72 by omega, show j ≠ 73 by omega, show j ≠ 83 by omega]

private def afterFreeMaskStore {w : ℕ} (m : Mem w) (head : Block w) (addr : ℕ) : Mem w :=
  { m.setReg 7 (.word (BitVec.ofNat w 20)) with
    heap := Function.update m.heap addr
      (some { head with data := Function.update head.data 20 (m.regs 69) }) }

private theorem storeInsertionFreeMask_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 25 ≤ head.size)
    (hown : head.callerOwned = false) (hptr : m.regs 85 = .ptr addr) (hh : m.heap addr = some head) :
    run junk storeInsertionFreeMask ω ⟨0, m, .running⟩ 3 =
      ⟨2, afterFreeMaskStore m head addr, .halted⟩ := by
  have h20 : 20 < 2 ^ w :=
    (show 20 < 2 ^ (5 : ℕ) by decide).trans_le (Nat.pow_le_pow_right (by decide) hw)
  simp [run, Function.iterate_succ_apply', step, storeInsertionFreeMask, afterFreeMaskStore, hown, hptr, hh,
    Mem.setReg, Function.update, Nat.mod_eq_of_lt h20, show 20 < head.size by omega]

set_option maxHeartbeats 1100000 in
theorem storeInsertionFreeMask_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (before head : Block w) (keys slots : List ℕ)
    (addr keyAddr r s posWidth cap oldMask mask : ℕ) (hw : 5 ≤ w)
    (hsep : keyAddr ≠ addr) (hptr : m.regs 85 = .ptr addr)
    (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (haux : InsertionHeader before L.positions posWidth oldMask) (hframe : HeaderTailFrame before head)
    (hcap : ∃ block, m.heap keyAddr = some block ∧ cap ≤ block.size)
    (hfree : SlotAvailability cap mask slots) (hmask : m.regs 69 = .word (BitVec.ofNat w mask)) :
    let out := run junk storeInsertionFreeMask ω ⟨0, m, .running⟩ 3
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧ ∃ B,
        InsertionHeapNode out.mem addr keyAddr L keys slots r s posWidth cap mask B ∧
        B.size = before.size ∧ (∀ i, 25 ≤ i → B.data i = before.data i) := by
  intro out
  let B : Block w := { head with data := Function.update head.data 20 (m.regs 69) }
  let m' := afterFreeMaskStore m head addr
  have hOut : out = ⟨2, m', .halted⟩ :=
    storeInsertionFreeMask_state junk ω m head addr hw (hframe.size.symm ▸ haux.size)
      (hframe.owner.trans haux.owned) hptr hnode.header
  have hHeap : m'.heap addr = some B := by simp [m', afterFreeMaskStore, B]
  have hOther (j : ℕ) (hj : j ≠ addr) : m'.heap j = m.heap j := by simp [m', afterFreeMaskStore, hj]
  have hSpace : m'.space = m.space := by
    unfold Mem.space
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : j = addr
    · subst j
      rw [hHeap, hnode.header]
    · rw [hOther j he]
  have hSizes : blockSizes m' = blockSizes m := by
    funext j
    by_cases he : j = addr
    · subst j
      rw [blockSizes, blockSizes, hHeap, hnode.header]
      rfl
    · simp [blockSizes, hOther j he]
  have hData (j : ℕ) (hj : j ≠ 20) : B.data j = head.data j := by
    simp [B, Function.update_of_ne hj]
  rw [hOut]
  refine ⟨rfl, rfl, rfl, hSpace, hSizes, hOther, B, ⟨?_, ?_, ?_, hfree⟩, hframe.size, ?_⟩
  · refine ⟨hHeap, hnode.headerSize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [hData _ (by omega)]
      exact hnode.firstWords i hi
    · intro i hi
      have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [hData _ (by omega)]
      exact hnode.secondWords i hi
    · intro i hi
      have h5 : i < 5 := by simpa [fixedMatchWords] using hi
      rw [hData _ (by omega)]
      exact hnode.matchingWords i hi
    · exact (hData _ (by decide)).trans hnode.mask
    · exact (hData _ (by decide)).trans hnode.pointer
    · exact (hData _ (by decide)).trans hnode.slotWord
    · exact (hData _ (by decide)).trans hnode.slotWidth
    · refine ⟨?_, hnode.keyBlock.distinct, hnode.keyBlock.wordFit⟩
      rw [hOther _ hsep]
      exact hnode.keyBlock.contents
  · refine ⟨hframe.size.symm ▸ haux.size, hframe.owner.trans haux.owned, ?_, ?_, ?_, ?_, ?_⟩
    · simp [B, hmask]
    · exact (hData _ (by decide)).trans ((hframe.data _ (by decide)).trans haux.rawPositions)
    · exact (hData _ (by decide)).trans ((hframe.data _ (by decide)).trans haux.rawRepeat)
    · exact (hData _ (by decide)).trans ((hframe.data _ (by decide)).trans haux.rawGuard)
    · exact (hData _ (by decide)).trans ((hframe.data _ (by decide)).trans haux.rawWidth)
  · rw [hOther _ hsep]
    exact hcap
  · intro i hi
    exact (hData i (by omega)).trans (hframe.data i (by omega))

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem SlottedHeapNode.copy {w : ℕ} {m a : Mem w} {addr keyAddr : ℕ}
    {L : ProjectionLayout} {keys slots : List ℕ} {r s : ℕ} {head : Block w}
    (h : SlottedHeapNode m addr keyAddr L keys slots r s head) (he : a.heap = m.heap) :
    SlottedHeapNode a addr keyAddr L keys slots r s head :=
  ⟨(congrFun he addr).trans h.header, h.headerSize, h.firstWords, h.secondWords,
    h.matchingWords, h.mask, h.pointer, h.slotWord, h.slotWidth, h.keyBlock.copy he⟩

theorem SlottedLookupReady.copyRange {w : ℕ} {m a : Mem w} {L : ProjectionLayout}
    {keys slots : List ℕ} {keyAddr r s x : ℕ}
    (h : SlottedLookupReady m L keys slots keyAddr r s x) (he : a.heap = m.heap)
    (hr : ∀ i, 10 ≤ i → i ≤ 34 → a.regs i = m.regs i) :
    SlottedLookupReady a L keys slots keyAddr r s x := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, h.keyBlock.copy he⟩
  · intro i hi
    have ht : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [hr _ (by omega) (by omega)]; exact h.project.first i hi
  · intro i hi
    have ht : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [hr _ (by omega) (by omega)]; exact h.project.second i hi
  · rw [hr _ (by decide) (by decide)]; exact h.project.mask
  · rw [hr _ (by decide) (by decide)]; exact h.project.input
  · rw [hr _ (by decide) (by decide)]; exact h.project.ret
  · intro i hi
    have ht : i < 5 := by simpa [fixedMatchWords] using hi
    rw [hr _ (by omega) (by omega)]; exact h.rows i hi
  · rw [hr _ (by decide) (by decide)]; exact h.keyPointer
  · rw [hr _ (by decide) (by decide)]; exact h.outerReturn
  · rw [hr _ (by decide) (by decide)]; exact h.slotWord
  · rw [hr _ (by decide) (by decide)]; exact h.slotWidth

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private theorem PositionRankReady.copy {w : ℕ} {m a : Mem w} {positions : List ℕ} {r : ℕ}
    (h : PositionRankReady m positions r)
    (he : ∀ i, i = 68 ∨ (70 ≤ i ∧ i ≤ 73) → a.regs i = m.regs i) :
    PositionRankReady a positions r := by
  constructor
  · rw [he _ (by decide)]; exact h.positionsWord
  · rw [he _ (by decide)]; exact h.repeatWord
  · rw [he _ (by decide)]; exact h.guardWord
  · rw [he _ (by decide)]; exact h.fieldWidth
  · rw [he _ (by decide)]; exact h.ret

private theorem storePositionRank_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) (dst : ℕ) :
    run junk (storePositionRank dst) ω ⟨0, m, .running⟩ 2 =
      ⟨1, m.setReg dst (m.regs 0), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, storePositionRank]

private theorem finishPositionBand_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (low span : ℕ) (hfit : low < 2 ^ w)
    (hlo : m.regs 78 = .word (BitVec.ofNat w low))
    (hhi : m.regs 0 = .word (BitVec.ofNat w (low + span))) :
    run junk finishPositionBand ω ⟨0, m, .running⟩ 2 =
      ⟨1, m.setReg 79 (.word (BitVec.ofNat w span)), .halted⟩ := by
  have hsub : BitVec.ofNat w (low + span) - BitVec.ofNat w low = BitVec.ofNat w span := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ hfit (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp [run, Function.iterate_succ_apply', step, finishPositionBand, hlo, hhi, BinOp.eval, hsub]

attribute [local irreducible] run

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Three packed ranks locate the new bit's column and the interval of
retained factors whose projection shift changes. -/
theorem rankProjectionBand_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (p r : ℕ) (hV : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs)
    (hpReg : m.regs 35 = .word (BitVec.ofNat w p)) (hb : m.regs 22 = .word (BitVec.ofNat w L.blockWidth))
    (h : PositionRankReady m L.positions r) (hr : 0 < r) (hrw : r ≤ w)
    (hsize : r * L.positions.length ≤ w) (hbound : 2 * L.blockWidth * L.pairs < 2 ^ (r - 1))
    (hpositions : ∀ q ∈ L.positions, q < 2 ^ (r - 1)) (hsort : L.positions.Pairwise (· ≤ ·)) :
    let W := BitVec.ofNat w
    let j := p / L.blockWidth
    let out := run junk rankProjectionBand ω ⟨0, m, .running⟩ 71
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 77 = .word (W ((L.positions.filter fun q => decide (q < p)).length)) ∧
      out.mem.regs 78 = .word (W (positionsBeforeBlock L.blockWidth j L.positions).length) ∧
      out.mem.regs 79 = .word (W (positionsInBlock L.blockWidth j L.positions).length) := by
  intro W j out
  let b := L.blockWidth
  let xs := L.positions
  let col := (xs.filter fun q => decide (q < p)).length
  let low := (positionsBeforeBlock b j xs).length
  let span := (positionsInBlock b j xs).length
  have hcap : b * (2 * L.pairs) = 2 * L.blockWidth * L.pairs := by dsimp [b]; ring
  have hEndFit : b * (j + 1) < 2 ^ (r - 1) := by
    have hb := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hp)
    exact hb.trans_lt (by rw [hcap]; exact hbound)
  have hStartFit : b * j < 2 ^ (r - 1) :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans_lt hEndFit
  have hpFit : p < 2 ^ (r - 1) := by
    have hs := Nat.lt_succ_self j
    have ht := (Nat.div_lt_iff_lt_mul hV.block_pos).mp (show p / b < j + 1 from hs)
    rw [Nat.mul_comm] at ht
    exact ht.trans hEndFit
  have lowFit : low < 2 ^ w := by
    have hL : low ≤ xs.length := List.length_filter_le _ _
    have hX : xs.length ≤ w := (show xs.length ≤ r * xs.length by
      simpa using Nat.mul_le_mul_right xs.length hr).trans hsize
    exact (hL.trans hX).trans_lt Nat.lt_two_pow_self
  let a := run junk prepareBlockEndpoints ω ⟨0, m, .running⟩ 4
  obtain ⟨aH, aHeap, aNext, aCoin, _, aLow, aHigh⟩ :=
    prepareBlockEndpoints_correct junk ω m L p hV hp hpReg hb
  have aKeep i (hi : i < 74) : a.mem.regs i = m.regs i :=
    run_preserves_outside junk ω (show writesAmong prepareBlockEndpoints [74,75,76] = true by decide)
      ⟨0, m, .running⟩ 4 i (by simp; omega)
  have aReady := h.copy (fun i hi => aKeep i (by omega))
  let c := run junk (rankRawPositions 35) ω ⟨0, a.mem, .running⟩ 20
  obtain ⟨cH, cRank, cHeap, cNext, cCoin⟩ := rankRawPositions_correct junk ω a.mem xs r p 35 aReady
    ((aKeep _ (by decide)).trans hpReg) hr hrw hsize hpFit hpositions hsort
  have cKeep i (hi : 10 ≤ i) : c.mem.regs i = a.mem.regs i :=
    run_preserves_high junk ω (show writesBelow (rankRawPositions 35) 10 = true by decide)
      ⟨0, a.mem, .running⟩ 20 i hi
  have cReady := aReady.copy (fun i hi => cKeep i (by omega))
  let d := run junk (storePositionRank 77) ω ⟨0, c.mem, .running⟩ 2
  have hd : d = ⟨1, c.mem.setReg 77 (c.mem.regs 0), .halted⟩ := storePositionRank_state junk ω c.mem 77
  have dKeep i (hi : i ≠ 77) : d.mem.regs i = c.mem.regs i := by
    rw [hd]; simp [Mem.setReg, Function.update, hi]
  have dReady := cReady.copy (fun i hi => dKeep i (by omega))
  let e := run junk (rankRawPositions 75) ω ⟨0, d.mem, .running⟩ 20
  obtain ⟨eH, eRank, eHeap, eNext, eCoin⟩ := rankRawPositions_correct junk ω d.mem xs r (b * j) 75 dReady
    ((dKeep _ (by decide)).trans ((cKeep _ (by decide)).trans aLow)) hr hrw hsize hStartFit hpositions hsort
  have eKeep i (hi : 10 ≤ i) : e.mem.regs i = d.mem.regs i :=
    run_preserves_high junk ω (show writesBelow (rankRawPositions 75) 10 = true by decide)
      ⟨0, d.mem, .running⟩ 20 i hi
  have eReady := dReady.copy (fun i hi => eKeep i (by omega))
  have eLow : e.mem.regs 0 = .word (W low) := by
    simpa [low, positionsBeforeBlock_eq b j xs hV.block_pos] using eRank
  let f := run junk (storePositionRank 78) ω ⟨0, e.mem, .running⟩ 2
  have hf : f = ⟨1, e.mem.setReg 78 (e.mem.regs 0), .halted⟩ := storePositionRank_state junk ω e.mem 78
  have fKeep i (hi : i ≠ 78) : f.mem.regs i = e.mem.regs i := by
    rw [hf]; simp [Mem.setReg, Function.update, hi]
  have fReady := eReady.copy (fun i hi => fKeep i (by omega))
  have fHigh : f.mem.regs 76 = .word (W (b * (j + 1))) :=
    (fKeep _ (by decide)).trans ((eKeep _ (by decide)).trans ((dKeep _ (by decide)).trans
      ((cKeep _ (by decide)).trans aHigh)))
  let g := run junk (rankRawPositions 76) ω ⟨0, f.mem, .running⟩ 20
  obtain ⟨gH, gRank, gHeap, gNext, gCoin⟩ := rankRawPositions_correct junk ω f.mem xs r (b * (j + 1)) 76 fReady
    fHigh hr hrw hsize hEndFit hpositions hsort
  have gKeep i (hi : 10 ≤ i) : g.mem.regs i = f.mem.regs i :=
    run_preserves_high junk ω (show writesBelow (rankRawPositions 76) 10 = true by decide)
      ⟨0, f.mem, .running⟩ 20 i hi
  have gReady := fReady.copy (fun i hi => gKeep i (by omega))
  have gLow : g.mem.regs 78 = .word (W low) := by
    rw [gKeep _ (by decide), hf]
    simpa [Mem.setReg, Function.update] using eLow
  have gCol : g.mem.regs 77 = .word (W col) := by
    rw [gKeep _ (by decide), fKeep _ (by decide), eKeep _ (by decide), hd]
    simpa [Mem.setReg, Function.update] using cRank
  have gHigh : g.mem.regs 0 = .word (W (low + span)) := by
    rw [show low + span = (xs.filter fun q => decide (q < b * (j + 1))).length from
      block_slice_end b j xs hV.block_pos hsort]
    exact gRank
  let z := run junk finishPositionBand ω ⟨0, g.mem, .running⟩ 2
  have hz : z = ⟨1, g.mem.setReg 79 (.word (W span)), .halted⟩ :=
    finishPositionBand_state junk ω g.mem low span lowFit gLow gHigh
  have trace : FragmentSequenceTrace junk ω 68 projectionBandStages 70 m z.mem :=
    .consChecked (by decide) (by decide) h.ret aH
      (.consChecked (by decide) (by decide) aReady.ret cH
        (.consChecked (by decide) (by decide) cReady.ret (congrArg Config.status hd)
          (.consChecked (by decide) (by decide) dReady.ret eH
            (.consChecked (by decide) (by decide) eReady.ret (congrArg Config.status hf)
              (.consChecked (by decide) (by decide) fReady.ret gH
                (.consChecked (by decide) (by decide) gReady.ret (congrArg Config.status hz) (.nil _)))))))
  have hOut : out = ⟨(linkSequence 68 0 projectionBandStages).length, z.mem, .halted⟩ := trace.halt junk ω 68
  have dFrame : d.mem.heap = c.mem.heap ∧ d.mem.next = c.mem.next ∧ d.mem.coin = c.mem.coin := by
    rw [hd]; exact ⟨rfl, rfl, rfl⟩
  have fFrame : f.mem.heap = e.mem.heap ∧ f.mem.next = e.mem.next ∧ f.mem.coin = e.mem.coin := by
    rw [hf]; exact ⟨rfl, rfl, rfl⟩
  rw [hOut, hz]
  refine ⟨rfl, gHeap.trans (fFrame.1.trans (eHeap.trans (dFrame.1.trans (cHeap.trans aHeap)))),
    gNext.trans (fFrame.2.1.trans (eNext.trans (dFrame.2.1.trans (cNext.trans aNext)))),
    gCoin.trans (fFrame.2.2.trans (eCoin.trans (dFrame.2.2.trans (cCoin.trans aCoin)))), ?_, ?_, ?_⟩
  · simpa [Mem.setReg, Function.update] using gCol
  · simpa [Mem.setReg, Function.update] using gLow
  · simp [Mem.setReg, Function.update, W, span, xs, b]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem repairProjection_with_inputs {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p width k : ℕ)
    (h : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs) (hk : 2 ≤ k)
    (hread : ProjectionRepairReady m L p width (k ^ 2 / 2))
    (hw : width ≤ w) (hfit : width * (k ^ 2 / 2) ≤ w)
    (hsize : L.bitOffset ≤ width - 1) (hmax : k ^ 2 / 2 ≤ L.maxShift + 1)
    (hcard : (bitSupport (L.mask ||| 2 ^ p)).card ≤ k) :
    let W := BitVec.ofNat w
    let out := run junk repairProjection ω ⟨0, m, .running⟩ 92
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 15 = .word (W (L.blockWidth * reversedPairIndex L.pairs (p / L.blockWidth))) ∧
      ProjectionRepairReady out.mem L p width (k ^ 2 / 2) ∧
      ∃ s < k ^ 2 / 2, (L.reset p s).Valid w ∧
        out.mem.regs 0 = .word (W (projectionShiftWord (L.reset p s))) ∧
        out.mem.regs 16 = .word (W (L.reset p s).mask) ∧ out.mem.regs 19 = .word (W s) := by
  intro W out
  obtain ⟨hHalt, hHeap, hNext, hCoin, hResult⟩ :=
    fusion_projection_repair junk ω m L p width k h hp hk hread hw hfit hsize hmax hcard
  have keep (j : ℕ) (hj : 20 ≤ j) : out.mem.regs j = m.regs j :=
    run_preserves_high junk ω (show writesBelow repairProjection 20 = true by decide)
      ⟨0, m, .running⟩ 92 j hj
  let a := run junk prepareProjectionRepair ω ⟨0, m, .running⟩ 18
  obtain ⟨aHalt, _, aOffset, _⟩ :=
    prepareProjectionRepair_correct junk ω m L p h hp hread.mask hread.blockWidth hread.pairs hread.newBit
  let pre : Program := linkSequence 32 0 [prepareProjectionRepair]
  let tail : Program := linkSequence 32 0 (repairStages.drop 1) ++ [.halt]
  have hProgram : repairProjection = pre ++ tail.map (Instr.relocated pre.length) := by rfl
  have trace : FragmentSequenceTrace junk ω 32 [prepareProjectionRepair] 18 m a.mem :=
    .consChecked (by decide) (by decide) hread.ret aHalt (.nil _)
  obtain ⟨s, hs, hEnter⟩ := trace.link junk ω 32 [] (tail.map (Instr.relocated pre.length))
  have hHead : run junk repairProjection ω ⟨0, m, .running⟩ s = ⟨pre.length, a.mem, .running⟩ := by
    rw [hProgram]
    simpa only [List.length_nil, List.nil_append, Nat.zero_add, pre] using hEnter
  have hSuffix : run junk repairProjection ω ⟨pre.length, a.mem, .running⟩ (92 - s) =
      offsetConfig pre.length (run junk tail ω ⟨0, a.mem, .running⟩ (92 - s)) := by
    rw [hProgram]
    have hSafe : ClosedFragment tail := (checkLinkedFragment_sound
      (show checkLinkedFragment tail 15 = true by decide)).1
    have hStart : 0 < tail.length := by decide
    simpa only [List.append_nil, offsetConfig, Nat.add_zero] using
      run_closed_relocated junk ω pre tail [] ⟨0, a.mem, .running⟩ (92 - s) hSafe hStart
  have hFull : out = offsetConfig pre.length (run junk tail ω ⟨0, a.mem, .running⟩ (92 - s)) := by
    change run junk repairProjection ω ⟨0, m, .running⟩ 92 = _
    conv_lhs => rw [show 92 = s + (92 - s) by omega]
    rw [run_add_steps, hHead, hSuffix]
  have hOff : out.mem.regs 15 = .word (W (L.blockWidth * reversedPairIndex L.pairs (p / L.blockWidth))) := by
    rw [hFull]
    change (run junk tail ω ⟨0, a.mem, .running⟩ (92 - s)).mem.regs 15 = _
    have hPriv : PrivateRegister tail 15 := (checkLinkedFragment_sound
      (show checkLinkedFragment tail 15 = true by decide)).2
    exact (run_private_register junk ω hPriv ⟨0, a.mem, .running⟩ (92 - s)).trans aOffset
  exact ⟨hHalt, hHeap, hNext, hCoin, hOff, hread.copy keep, hResult⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem packed_shift_at {L : ProjectionLayout} {w j : ℕ} (hV : L.Valid w) (hj : j < 2 * L.pairs) :
    (projectionShiftWord L >>> (L.blockWidth * reversedPairIndex L.pairs j)) &&& (2 ^ L.blockWidth - 1) =
      2 ^ L.shift j := by
  let xs := shiftFields L.pairs (fun i => 2 ^ L.shift i)
  have hk : reversedPairIndex L.pairs j < xs.length := by
    simpa [xs, shiftFields] using reversedPairIndex_lt hj
  have hfit : ∀ x ∈ xs, x < 2 ^ L.blockWidth := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    have h := hV.shifts_fit _ (reversedPairIndex_lt hi')
    exact Nat.pow_lt_pow_right (by decide) (h.trans_lt hV.maxShift_lt)
  change (pack L.blockWidth xs >>> (L.blockWidth * reversedPairIndex L.pairs j)) &&& _ = _
  rw [pack_get_field L.blockWidth xs _ hk hfit]
  simp [xs, shiftFields, reversedPairIndex_twice hj]

set_option maxHeartbeats 1100000 in
theorem readOldProjectionShift_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (j : ℕ) (hV : L.Valid w) (hj : j < 2 * L.pairs)
    (hword : m.regs 21 = .word (BitVec.ofNat w (projectionShiftWord L)))
    (hwidth : m.regs 22 = .word (BitVec.ofNat w L.blockWidth))
    (hoff : m.regs 15 = .word (BitVec.ofNat w (L.blockWidth * reversedPairIndex L.pairs j))) :
    let f := run junk readOldProjectionShift ω ⟨0, m, .running⟩ 7
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 90 = .word (BitVec.ofNat w (L.shift j)) := by
  intro f
  let W := BitVec.ofNat w
  let o := L.blockWidth * reversedPairIndex L.pairs j
  let v := projectionShiftWord L
  have hb : L.blockWidth ≤ w :=
    (Nat.le_add_right _ _).trans (hV.packed_fit.trans (hV.offset_lt.le.trans hV.flags_fit))
  have hw : 0 < w := hV.block_pos.trans_le hb
  have ho : o < 2 ^ w := by
    have hm := Nat.mul_le_mul_left L.blockWidth (reversedPairIndex_lt hj).le
    have hc : L.blockWidth * (2 * L.pairs) ≤ w := by
      convert hV.input_fit using 1 <;> ring
    exact (hm.trans hc).trans_lt Nat.lt_two_pow_self
  have hv : v < 2 ^ w := by
    let xs := shiftFields L.pairs (fun i => 2 ^ L.shift i)
    have hfit : ∀ x ∈ xs, x < 2 ^ L.blockWidth := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' := List.mem_range.mp hi
      exact Nat.pow_lt_pow_right (by decide)
        ((hV.shifts_fit _ (reversedPairIndex_lt hi')).trans_lt hV.maxShift_lt)
    have hbnd := pack_bound L.blockWidth xs hfit
    have hcap : L.blockWidth * xs.length ≤ w := by
      simp only [xs, shiftFields, List.length_map, List.length_range]
      convert hV.input_fit using 1 <;> ring
    exact hbnd.trans_le (Nat.pow_le_pow_right (by decide) hcap)
  have hs : 2 ^ L.shift j < 2 ^ w := Nat.pow_lt_pow_right (by decide)
    (((hV.shifts_fit _ hj).trans_lt hV.maxShift_lt).trans_le hb)
  have hS : W v >>> (W o).toNat = W (v >>> o) := word_shr w v o hv ho
  have hM : (1#w <<< (W L.blockWidth).toNat) - 1#w = W (2 ^ L.blockWidth - 1) :=
    word_mask w _ hw (hb.trans_lt Nat.lt_two_pow_self)
  have hAnd : W (v >>> o) &&& W (2 ^ L.blockWidth - 1) = W (2 ^ L.shift j) := by
    rw [← BitVec.ofNat_and, packed_shift_at hV hj]
  have hNat : (W (2 ^ L.shift j)).toNat = 2 ^ L.shift j := by
    simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  dsimp only [W, v, o] at hS hM hAnd hNat
  simp [f, run, Function.iterate_succ_apply', step, readOldProjectionShift, Mem.setReg, Function.update,
    BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow, hword, hwidth, hoff, hS, hM, hAnd, hNat]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

structure RepairFactorBandReady {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p s : ℕ) : Prop where
  factors : m.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  oldShift : m.regs 90 = .word (BitVec.ofNat w (L.shift (p / L.blockWidth)))
  newShift : m.regs 19 = .word (BitVec.ofNat w s)
  fieldWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  lowerRank : m.regs 78 =
    .word (BitVec.ofNat w (positionsBeforeBlock L.blockWidth (p / L.blockWidth) L.positions).length)
  bandCount : m.regs 79 =
    .word (BitVec.ofNat w (positionsInBlock L.blockWidth (p / L.blockWidth) L.positions).length)

attribute [local irreducible] run

set_option maxHeartbeats 1900000 in
theorem repairRetainedProjectionFactors_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p s : ℕ) (hV : L.Valid w) (hNew : (L.reset p s).Valid w)
    (hp : p / L.blockWidth < 2 * L.pairs) (hsort : L.positions.Pairwise (· ≤ ·))
    (h : RepairFactorBandReady m L p s) :
    let f := run junk repairRetainedProjectionFactors ω ⟨0, m, .running⟩ 14
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields (L.reset p s)))) := by
  intro f
  let W := BitVec.ofNat w
  let j := p / L.blockWidth
  let old := L.shift j
  let lo := positionsBeforeBlock L.blockWidth j L.positions
  let band := positionsInBlock L.blockWidth j L.positions
  let hi := positionsAfterBlock L.blockWidth j L.positions
  let r := L.flagsWidth
  let delta := if s < old then old - s else s - old
  let flag : BitVec w := if s < old then 1 else 0
  let base := ((m.setReg 1 (.word (W (r * lo.length)))).setReg 2 (.word (W (r * band.length)))).setReg 9 (.word flag)
  let start := base.setReg 3 (.word (W delta))
  have hparts : L.positions = lo ++ band ++ hi :=
    (sorted_block_slice L.blockWidth j L.positions hsort).symm
  have hin : ∀ q ∈ band, q / L.blockWidth = j := fun q hq =>
    of_decide_eq_true (List.mem_filter.mp hq).2
  have hout : ∀ q ∈ lo ++ hi, q / L.blockWidth ≠ j := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact Nat.ne_of_lt (of_decide_eq_true (List.mem_filter.mp hq).2)
    · exact Nat.ne_of_gt (of_decide_eq_true (List.mem_filter.mp hq).2)
  have hmax : L.maxShift ≤ w :=
    (Nat.le_add_left _ _).trans (hV.packed_fit.trans (hV.offset_lt.le.trans hV.flags_fit))
  have hs : s ≤ L.maxShift := by
    have hs := hNew.shifts_fit j hp
    change Function.update L.shift j s j ≤ L.maxShift at hs
    simpa using hs
  have oldFits : old < 2 ^ w := ((hV.shifts_fit _ hp).trans hmax).trans_lt Nat.lt_two_pow_self
  have newFits : s < 2 ^ w := (hs.trans hmax).trans_lt Nat.lt_two_pow_self
  have hws : 0 < w := hV.block_pos.trans_le
    ((Nat.le_add_right _ _).trans (hV.packed_fit.trans (hV.offset_lt.le.trans hV.flags_fit)))
  have hmul1 : W r * W lo.length = W (r * lo.length) := BitVec.ofNat_mul_ofNat _ _
  have hmul2 : W r * W band.length = W (r * band.length) := BitVec.ofNat_mul_ofNat _ _
  have hsword : (W s).toNat = s := by simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt newFits]
  have howord : (W old).toNat = old := by simp only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt oldFits]
  have hstart : start = base.putWords 0
      [pack r (reorderFields L), r * lo.length, r * band.length, delta] := by
    have hself : base.putWords 0 [pack r (reorderFields L), r * lo.length, r * band.length] = base := by
      apply Mem.putWords_existing
      intro i hi
      have hi3 : i < 3 := by simpa using hi
      interval_cases i <;> simp [base, W, Mem.setReg, Function.update, r, h.factors]
    calc
      start = (base.putWords 0 [pack r (reorderFields L), r * lo.length,
          r * band.length]).setReg 3 (.word (W delta)) := congrArg (fun m => m.setReg 3 (.word (W delta))) hself.symm
      _ = _ := rfl
  have hShift := shiftProjectionFactors_correct junk ω base L p s lo band hi hV hNew hp hparts hin hout
  let decideRight := decide (old ≤ s)
  have hRep : run junk (shiftPackedBand decideRight) ω ⟨0, start, .running⟩ 9 =
      run junk (shiftPackedBand decideRight) ω ⟨0, base.putWords 0
        [pack r (reorderFields L), r * lo.length, r * band.length, delta], .running⟩ 9 := by rw [hstart]
  have hDelta : (if decideRight then s - old else old - s) = delta := by
    by_cases hsl : s < old
    · simp [decideRight, delta, hsl, Nat.not_le_of_gt hsl]
    · simp [decideRight, delta, hsl, Nat.le_of_not_gt hsl]
  have hSpec :
      let z := run junk (shiftPackedBand decideRight) ω ⟨0, start, .running⟩ 9
      z.status = .halted ∧ z.mem.regs 0 = .word (W (pack r (reorderFields (L.reset p s)))) ∧
        z.mem.heap = m.heap ∧ z.mem.next = m.next ∧ z.mem.coin = m.coin := by
    dsimp only
    rw [hRep]
    dsimp only at hShift
    change _ ∧ _ ∧ _ at hShift
    simpa only [decideRight, r, j, old, hDelta, base, Mem.setReg] using hShift
  have hPrefix : run junk repairRetainedProjectionFactors ω ⟨0, m, .running⟩ 4 =
      ⟨if s < old then 14 else 4, base, .running⟩ := by
    dsimp only [r, W, old, j, lo, band] at hmul1 hmul2 hsword howord
    by_cases hslt : s < old <;>
      simp [run, Function.iterate_succ_apply', step, repairRetainedProjectionFactors, leftBandPrefix,
        rightBandPrefix, Mem.setReg, Function.update, BinOp.eval, base, flag, r, W, old, j,
        -BitVec.toNat_ofNat, hmul1, hmul2, hsword, howord, h.fieldWidth, h.lowerRank, h.bandCount,
        h.newShift, h.oldShift, hslt, hws.ne'] <;> rfl
  have hExec :
      f.status = (run junk (shiftPackedBand decideRight) ω ⟨0, start, .running⟩ 9).status ∧
      f.mem = (run junk (shiftPackedBand decideRight) ω ⟨0, start, .running⟩ 9).mem := by
    change (run junk repairRetainedProjectionFactors ω ⟨0, m, .running⟩ 14).status = _ ∧ _
    dsimp only [f]
    rw [show 14 = 4 + (1 + 9) by decide, run_add_steps, hPrefix, run_add_steps]
    by_cases hsl : s < old
    · have hsub := BitVec.ofNat_sub_ofNat_of_le old s newFits hsl.le
      have hstep : run junk repairRetainedProjectionFactors ω ⟨14, base, .running⟩ 1 =
          ⟨15, start, .running⟩ := by
        simp [run, step, repairRetainedProjectionFactors, leftBandPrefix, rightBandPrefix, shiftPackedBand,
          start, base, delta, W, old, j, hsl, Mem.setReg, Function.update, BinOp.eval, h.oldShift,
          h.newShift, hsub]
      have hrel := run_closed_relocated junk ω leftBandPrefix (shiftPackedBand false) []
        ⟨0, start, .running⟩ 9 (checkLinkedFragment_sound (by decide : checkLinkedFragment (shiftPackedBand false) 100 = true)).1
        (by change 0 < (shiftPackedBand false).length; decide)
      have hrel' : run junk repairRetainedProjectionFactors ω ⟨15, start, .running⟩ 9 =
          offsetConfig 15 (run junk (shiftPackedBand false) ω ⟨0, start, .running⟩ 9) := by
        simpa only [repairRetainedProjectionFactors, List.append_nil, show leftBandPrefix.length = 15 by decide,
          show (shiftPackedBand false).map (Instr.relocated 15) = shiftPackedBand false by rfl,
          offsetConfig, Nat.add_zero] using hrel
      simp only [if_pos hsl, hstep, hrel', offsetConfig, decideRight, Nat.not_le_of_gt hsl, decide_false]
      exact ⟨trivial, trivial⟩
    · have hle := Nat.le_of_not_gt hsl
      have hsub := BitVec.ofNat_sub_ofNat_of_le s old oldFits hle
      have hstep : run junk repairRetainedProjectionFactors ω ⟨4, base, .running⟩ 1 =
          ⟨5, start, .running⟩ := by
        simp [run, step, repairRetainedProjectionFactors, leftBandPrefix, rightBandPrefix, shiftPackedBand,
          start, base, delta, W, old, j, hsl, Mem.setReg, Function.update, BinOp.eval, h.oldShift,
          h.newShift, hsub]
      let suf : Program := [.bin .sub 3 90 19] ++ shiftPackedBand false
      have hrel := run_closed_relocated junk ω rightBandPrefix (shiftPackedBand true) suf
        ⟨0, start, .running⟩ 9 (checkLinkedFragment_sound (by decide : checkLinkedFragment (shiftPackedBand true) 100 = true)).1
        (by change 0 < (shiftPackedBand true).length; decide)
      have hrel' : run junk repairRetainedProjectionFactors ω ⟨5, start, .running⟩ 9 =
          offsetConfig 5 (run junk (shiftPackedBand true) ω ⟨0, start, .running⟩ 9) := by
        simpa only [repairRetainedProjectionFactors, leftBandPrefix, suf, List.append_assoc,
          show rightBandPrefix.length = 5 by decide,
          show (shiftPackedBand true).map (Instr.relocated 5) = shiftPackedBand true by rfl,
          offsetConfig, Nat.add_zero] using hrel
      simp only [if_neg hsl, hstep, hrel', offsetConfig, decideRight, hle, decide_true]
      exact ⟨trivial, trivial⟩
  dsimp only at hSpec
  rw [hExec.1, hExec.2]
  exact ⟨hSpec.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2, hSpec.2.1⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

structure NewProjectionFactorReady {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p : ℕ) : Prop where
  oldFactors : m.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  rawBit : m.regs 35 = .word (BitVec.ofNat w p)
  chosenShift : m.regs 19 = .word (BitVec.ofNat w (L.shift (p / L.blockWidth)))
  columnRank : m.regs 77 = .word (BitVec.ofNat w (L.positions.filter fun a => decide (a < p)).length)
  blockWidth : m.regs 86 = .word (BitVec.ofNat w L.blockWidth)
  factorOffset : m.regs 87 = .word (BitVec.ofNat w L.bitOffset)
  fieldWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  ret : m.regs 89 ≠ .word 0

private theorem prepareNewProjectionFactor_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p : ℕ) (hV : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs)
    (h : NewProjectionFactorReady m L p) :
    let W := BitVec.ofNat w
    let j := p / L.blockWidth
    let k := (L.positions.filter fun a => decide (a < p)).length
    let moved := p % L.blockWidth + L.shift j
    let exponent := L.bitOffset - moved
    let base := (m.setReg 5 (.word (W exponent))).setReg 6 (.word 1)
    let out := base.putWords 0 [pack L.flagsWidth (reorderFields L), L.flagsWidth * k, L.flagsWidth,
      reorderFactor L.blockWidth L.bitOffset L.shift p]
    run junk prepareNewProjectionFactor ω ⟨0, m, .running⟩ 9 = ⟨8, out, .halted⟩ := by
  intro W j k moved exponent base out
  have hwords : p < 2 ^ w := by
    have he := (Nat.div_lt_iff_lt_mul hV.block_pos).mp hp
    rw [show 2 * L.pairs * L.blockWidth = 2 * L.blockWidth * L.pairs by ring] at he
    exact (he.trans_le hV.input_fit).trans Nat.lt_two_pow_self
  have hb : L.blockWidth < 2 ^ w :=
    (Nat.le_add_right L.blockWidth L.maxShift).trans_lt
      ((hV.packed_fit.trans (hV.offset_lt.le.trans hV.flags_fit)).trans_lt Nat.lt_two_pow_self)
  have hm : p % L.blockWidth < 2 ^ w := (Nat.mod_lt _ hV.block_pos).trans hb
  have hmod : W p % W L.blockWidth = W (p % L.blockWidth) := by
    apply BitVec.eq_of_toNat_eq
    simp only [W, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwords,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hm]
  have hMoved : moved ≤ L.bitOffset := reorderFactor_offset_fit hV p hp
  have hOff : L.bitOffset < 2 ^ w := hV.offset_lt.trans_le hV.flags_fit |>.trans Nat.lt_two_pow_self
  have ha : W (p % L.blockWidth) + W (L.shift j) = W moved := (BitVec.ofNat_add _ _).symm
  have hd : W L.bitOffset - W moved = W exponent :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (hMoved.trans_lt hOff) hMoved
  have hsh : 1#w <<< (W exponent).toNat = W (reorderFactor L.blockWidth L.bitOffset L.shift p) := by
    rw [word_shl w _ _ ((Nat.sub_le _ _).trans_lt hOff)]
    simp [Nat.shiftLeft_eq, reorderFactor, exponent, moved, j, W]
  have hmul : W L.flagsWidth * W k = W (L.flagsWidth * k) := BitVec.ofNat_mul_ofNat _ _
  dsimp only [W, j, k] at hmod ha hd hsh hmul
  simp [run, Function.iterate_succ_apply', step, prepareNewProjectionFactor, out, base, W, j, k,
    Mem.setReg, Mem.putWords, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.ofNat_pow,
    -BitVec.toNat_sub, h.rawBit, h.chosenShift, h.columnRank, h.blockWidth, h.factorOffset, h.fieldWidth,
    h.oldFactors, hmod, ha, hd, hsh, hmul]

attribute [local irreducible] run

/-- Install one new factor at the computed raw-position rank after
repairing the retained multipliers. The output is the final factor word. -/
theorem insertNewProjectionFactor_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (p : ℕ) (hV : L.Valid w) (hp : p / L.blockWidth < 2 * L.pairs)
    (hsort : L.positions.Pairwise (· ≤ ·)) (hfit : L.flagsWidth * (L.positions.length + 1) ≤ w)
    (h : NewProjectionFactorReady m L p) :
    let f := run junk insertNewProjectionFactor ω ⟨0, m, .running⟩ 20
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields (L.addPosition p)))) := by
  intro f
  let W := BitVec.ofNat w
  let j := p / L.blockWidth
  let k := (L.positions.filter fun a => decide (a < p)).length
  let exponent := L.bitOffset - (p % L.blockWidth + L.shift j)
  let base := (m.setReg 5 (.word (W exponent))).setReg 6 (.word 1)
  let a := run junk prepareNewProjectionFactor ω ⟨0, m, .running⟩ 9
  have ha : a = ⟨8, base.putWords 0 [pack L.flagsWidth (reorderFields L), L.flagsWidth * k, L.flagsWidth,
      reorderFactor L.blockWidth L.bitOffset L.shift p], .halted⟩ :=
    prepareNewProjectionFactor_state junk ω m L p hV hp h
  let b := run junk insertPackedRow ω ⟨0, a.mem, .running⟩ 10
  have hb : b.status = .halted ∧
      b.mem.regs 0 = .word (W (pack L.flagsWidth (reorderFields (L.addPosition p)))) ∧
      b.mem.heap = m.heap ∧ b.mem.next = m.next ∧ b.mem.coin = m.coin := by
    dsimp only [b]
    rw [ha]
    exact insertProjectionFactor_correct junk ω base L p hV hsort hfit
  have haR : a.mem.regs 89 ≠ .word 0 := by
    rw [ha]
    simpa [Mem.setReg, Mem.putWords, Function.update, base] using h.ret
  have ht : FragmentSequenceTrace junk ω 89 insertNewFactorStages 19 m b.mem :=
    .consChecked (by decide) (by decide) h.ret (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) haR hb.1 (.nil _))
  have hf : f = ⟨(linkSequence 89 0 insertNewFactorStages).length, b.mem, .halted⟩ := ht.halt junk ω 89
  rw [hf]
  exact ⟨rfl, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, hb.2.1⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

structure NovelFactorInputs {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p width k posWidth : ℕ) : Prop where
  repair : ProjectionRepairReady m L p width (k ^ 2 / 2)
  positions : PositionRankReady m L.positions posWidth
  bit : m.regs 35 = .word (BitVec.ofNat w p)
  oldFactors : m.regs 45 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  blockWidth : m.regs 86 = .word (BitVec.ofNat w L.blockWidth)
  bitOffset : m.regs 87 = .word (BitVec.ofNat w L.bitOffset)
  factorWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  factorReturn : m.regs 89 ≠ .word 0
  ret : m.regs 91 ≠ .word 0

private theorem saveChangedShiftAndMask_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveChangedShiftAndMask ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 40 (m.regs 0)).setReg 56 (m.regs 16), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveChangedShiftAndMask, Mem.setReg, Function.update]

private theorem loadRetainedFactors_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadRetainedFactors ω ⟨0, m, .running⟩ 2 = ⟨1, m.setReg 0 (m.regs 45), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadRetainedFactors]

private theorem saveNewFactorWord_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveNewFactorWord ω ⟨0, m, .running⟩ 2 = ⟨1, m.setReg 45 (m.regs 0), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveNewFactorWord]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3100000 in
/-- Add an absent significant bit to the descriptor. The program computes
a new projection shift, adjusts the contiguous factor band in either
direction, and inserts the factor for the new significant position. -/
theorem repairNovelFactorWords_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (p width k posWidth : ℕ)
    (hV : L.Valid w) (hFull : L.Complete) (hp : p / L.blockWidth < 2 * L.pairs)
    (hFresh : L.mask.testBit p = false) (hk : 2 ≤ k) (h : NovelFactorInputs m L p width k posWidth)
    (hWidth : width ≤ w) (hFit : width * (k ^ 2 / 2) ≤ w) (hOffset : L.bitOffset ≤ width - 1)
    (hMax : k ^ 2 / 2 ≤ L.maxShift + 1) (hCard : (bitSupport (L.mask ||| 2 ^ p)).card ≤ k)
    (hPos : 0 < posWidth) (hPosW : posWidth ≤ w) (hPosFit : posWidth * L.positions.length ≤ w)
    (hBound : 2 * L.blockWidth * L.pairs < 2 ^ (posWidth - 1))
    (hPosFields : ∀ q ∈ L.positions, q < 2 ^ (posWidth - 1))
    (hNewFit : L.flagsWidth * (L.positions.length + 1) ≤ w) (hCount : L.positions.length + 1 ≤ L.flagsWidth) :
    let W := BitVec.ofNat w
    let out := run junk repairNovelFactorWords ω ⟨0, m, .running⟩ 212
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 77 = .word (W (L.positions.filter fun q => decide (q < p)).length) ∧
      ∃ s < k ^ 2 / 2, let R := (L.reset p s).addPosition p
        R.Valid w ∧ R.Complete ∧
        out.mem.regs 40 = .word (W (projectionShiftWord R)) ∧
        out.mem.regs 45 = .word (W (pack L.flagsWidth (reorderFields R))) ∧
        out.mem.regs 56 = .word (W R.mask) := by
  intro W out
  let j := p / L.blockWidth
  let col := (L.positions.filter fun q => decide (q < p)).length
  let a := run junk repairProjection ω ⟨0, m, .running⟩ 92
  obtain ⟨aH, aHeap, aNext, aCoin, aOff, aReady, s, hs, hA, aShift, aMask, aNew⟩ :=
    repairProjection_with_inputs junk ω m L p width k hV hp hk h.repair hWidth hFit hOffset hMax hCard
  let R := (L.reset p s).addPosition p
  have hBitSet : (L.reset p s).mask.testBit p = true := by
    change (L.mask ||| 2 ^ p).testBit p = true
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    simp
  have hValid : R.Valid w := hA.addPosition p hp hBitSet hNewFit hCount
  have hComp : R.Complete := hFull.reset_add p s hFresh
  have aKeep (i : ℕ) (hi : 20 ≤ i) : a.mem.regs i = m.regs i :=
    run_preserves_high junk ω (show writesBelow repairProjection 20 = true by decide) ⟨0, m, .running⟩ 92 i hi
  let b := run junk saveChangedShiftAndMask ω ⟨0, a.mem, .running⟩ 3
  have hb : b = ⟨2, (a.mem.setReg 40 (a.mem.regs 0)).setReg 56 (a.mem.regs 16), .halted⟩ :=
    saveChangedShiftAndMask_state junk ω a.mem
  have bKeep i (h40 : i ≠ 40) (h56 : i ≠ 56) : b.mem.regs i = a.mem.regs i := by
    rw [hb]; simp [Mem.setReg, Function.update, h40, h56]
  have b40 : b.mem.regs 40 = .word (W (projectionShiftWord R)) := by
    rw [hb]
    change a.mem.regs 0 = _
    exact aShift
  have b56 : b.mem.regs 56 = .word (W R.mask) := by
    rw [hb]
    change a.mem.regs 16 = _
    exact aMask
  let c := run junk readOldProjectionShift ω ⟨0, b.mem, .running⟩ 7
  obtain ⟨cH, cHeap, cNext, cCoin, cOld⟩ := readOldProjectionShift_correct junk ω b.mem L j hV hp
    ((bKeep _ (by decide) (by decide)).trans aReady.weights)
    ((bKeep _ (by decide) (by decide)).trans aReady.blockWidth)
    ((bKeep _ (by decide) (by decide)).trans aOff)
  have cKeep i (hi : 10 ≤ i) (h90 : i ≠ 90) : c.mem.regs i = b.mem.regs i :=
    run_preserves_outside junk ω (show writesAmong readOldProjectionShift ([5, 6, 7, 90] : List ℕ) = true by decide)
      ⟨0, b.mem, .running⟩ 7 i (by simp; omega)
  have cRead i (hi : 20 ≤ i) (h40 : i ≠ 40) (h56 : i ≠ 56) (h90 : i ≠ 90) : c.mem.regs i = m.regs i :=
    (cKeep i (by omega) h90).trans ((bKeep i h40 h56).trans (aKeep i hi))
  have cPos : PositionRankReady c.mem L.positions posWidth := by
    constructor
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide)]; exact h.positions.positionsWord
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide)]; exact h.positions.repeatWord
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide)]; exact h.positions.guardWord
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide)]; exact h.positions.fieldWidth
    · rw [cRead _ (by decide) (by decide) (by decide) (by decide)]; exact h.positions.ret
  let d := run junk rankProjectionBand ω ⟨0, c.mem, .running⟩ 71
  have hsort : L.positions.Pairwise (· ≤ ·) := hFull.sorted.imp (fun he => he.le)
  obtain ⟨dH, dHeap, dNext, dCoin, dRank, dLo, dSpan⟩ :=
    rankProjectionBand_correct junk ω c.mem L p posWidth hV hp
      ((cRead _ (by decide) (by decide) (by decide) (by decide)).trans h.bit)
      ((cRead _ (by decide) (by decide) (by decide) (by decide)).trans h.repair.blockWidth)
      cPos hPos hPosW hPosFit hBound hPosFields hsort
  have dKeep i (hi : 10 ≤ i) (hout : i < 74 ∨ 79 < i) : d.mem.regs i = c.mem.regs i :=
    run_preserves_outside junk ω
      (show writesAmong rankProjectionBand (List.range 10 ++ [74, 75, 76, 77, 78, 79]) = true by decide)
      ⟨0, c.mem, .running⟩ 71 i (by simp; omega)
  let e := run junk loadRetainedFactors ω ⟨0, d.mem, .running⟩ 2
  have he : e = ⟨1, d.mem.setReg 0 (d.mem.regs 45), .halted⟩ := loadRetainedFactors_state junk ω d.mem
  have eKeep i (hi : i ≠ 0) : e.mem.regs i = d.mem.regs i := by
    rw [he]; simp [Mem.setReg, Function.update, hi]
  have eRead i (hi : 20 ≤ i) (hout : i < 74 ∨ 79 < i) (h40 : i ≠ 40) (h56 : i ≠ 56) (h90 : i ≠ 90) :
      e.mem.regs i = m.regs i :=
    (eKeep i (by omega)).trans ((dKeep i (by omega) hout).trans (cRead i hi h40 h56 h90))
  have nShift : e.mem.regs 19 = .word (W s) :=
    (eKeep _ (by decide)).trans ((dKeep _ (by decide) (by decide)).trans
      ((cKeep _ (by decide) (by decide)).trans ((bKeep _ (by decide) (by decide)).trans aNew)))
  have eReady : RepairFactorBandReady e.mem L p s := by
    refine ⟨?_, ?_, nShift, ?_, ?_, ?_⟩
    · rw [he]
      have he' := (dKeep 45 (by decide) (by decide)).trans
        ((cRead 45 (by decide) (by decide) (by decide) (by decide)).trans h.oldFactors)
      simpa [Mem.setReg, Function.update] using he'
    · exact (eKeep _ (by decide)).trans ((dKeep _ (by decide) (by decide)).trans cOld)
    · exact (eRead _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.factorWidth
    · exact (eKeep _ (by decide)).trans dLo
    · exact (eKeep _ (by decide)).trans dSpan
  let f := run junk repairRetainedProjectionFactors ω ⟨0, e.mem, .running⟩ 14
  obtain ⟨fH, fHeap, fNext, fCoin, fFactors⟩ :=
    repairRetainedProjectionFactors_correct junk ω e.mem L p s hV hA hp hsort eReady
  have fKeep i (hi : 10 ≤ i) : f.mem.regs i = e.mem.regs i :=
    run_preserves_high junk ω (show writesBelow repairRetainedProjectionFactors 10 = true by decide)
      ⟨0, e.mem, .running⟩ 14 i hi
  have fRead i (hi : 20 ≤ i) (hout : i < 74 ∨ 79 < i) (h40 : i ≠ 40) (h56 : i ≠ 56) (h90 : i ≠ 90) :
      f.mem.regs i = m.regs i :=
    (fKeep i (by omega)).trans (eRead i hi hout h40 h56 h90)
  have fReady : NewProjectionFactorReady f.mem (L.reset p s) p := by
    refine ⟨fFactors, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (fRead _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.bit
    · change f.mem.regs 19 = .word (W (Function.update L.shift j s j))
      rw [Function.update_self, fKeep _ (by decide)]
      exact nShift
    · exact (fKeep _ (by decide)).trans ((eKeep _ (by decide)).trans dRank)
    · exact (fRead _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.blockWidth
    · exact (fRead _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.bitOffset
    · exact (fRead _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.factorWidth
    · rw [fRead _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h.factorReturn
  let g := run junk insertNewProjectionFactor ω ⟨0, f.mem, .running⟩ 20
  obtain ⟨gH, gHeap, gNext, gCoin, gFactor⟩ :=
    insertNewProjectionFactor_correct junk ω f.mem (L.reset p s) p hA hp hsort hNewFit fReady
  have gKeep i (hi : 10 ≤ i) : g.mem.regs i = f.mem.regs i :=
    run_preserves_high junk ω (show writesBelow insertNewProjectionFactor 10 = true by decide)
      ⟨0, f.mem, .running⟩ 20 i hi
  have gEarlier i (hi : 10 ≤ i) (hout : i < 74 ∨ 79 < i) (h90 : i ≠ 90) : g.mem.regs i = b.mem.regs i :=
    (gKeep i hi).trans ((fKeep i hi).trans ((eKeep i (by omega)).trans ((dKeep i hi hout).trans (cKeep i hi h90))))
  let z := run junk saveNewFactorWord ω ⟨0, g.mem, .running⟩ 2
  have hz : z = ⟨1, g.mem.setReg 45 (g.mem.regs 0), .halted⟩ := saveNewFactorWord_state junk ω g.mem
  have hAF : a.mem.regs 91 ≠ .word 0 := by rw [aKeep _ (by decide)]; exact h.ret
  have hBF : b.mem.regs 91 ≠ .word 0 := by rw [bKeep _ (by decide) (by decide)]; exact hAF
  have hCF : c.mem.regs 91 ≠ .word 0 := by rw [cKeep _ (by decide) (by decide)]; exact hBF
  have hDF : d.mem.regs 91 ≠ .word 0 := by rw [dKeep _ (by decide) (by decide)]; exact hCF
  have hEF : e.mem.regs 91 ≠ .word 0 := by rw [eKeep _ (by decide)]; exact hDF
  have hFF : f.mem.regs 91 ≠ .word 0 := by rw [fKeep _ (by decide)]; exact hEF
  have hGF : g.mem.regs 91 ≠ .word 0 := by rw [gKeep _ (by decide)]; exact hFF
  have tr : FragmentSequenceTrace junk ω 91 novelFactorStages 211 m z.mem :=
    .consChecked (by decide) (by decide) h.ret aH
      (.consChecked (by decide) (by decide) hAF (congrArg Config.status hb)
        (.consChecked (by decide) (by decide) hBF cH
          (.consChecked (by decide) (by decide) hCF dH
            (.consChecked (by decide) (by decide) hDF (congrArg Config.status he)
              (.consChecked (by decide) (by decide) hEF fH
                (.consChecked (by decide) (by decide) hFF gH
                  (.consChecked (by decide) (by decide) hGF (congrArg Config.status hz) (.nil _))))))))
  have hRun : out = ⟨(linkSequence 91 0 novelFactorStages).length, z.mem, .halted⟩ := tr.halt junk ω 91
  have bF : b.mem.heap = a.mem.heap ∧ b.mem.next = a.mem.next ∧ b.mem.coin = a.mem.coin := by
    rw [hb]; exact ⟨rfl, rfl, rfl⟩
  have eF : e.mem.heap = d.mem.heap ∧ e.mem.next = d.mem.next ∧ e.mem.coin = d.mem.coin := by
    rw [he]; exact ⟨rfl, rfl, rfl⟩
  rw [hRun, hz]
  refine ⟨rfl, gHeap.trans (fHeap.trans (eF.1.trans (dHeap.trans (cHeap.trans (bF.1.trans aHeap))))),
    gNext.trans (fNext.trans (eF.2.1.trans (dNext.trans (cNext.trans (bF.2.1.trans aNext))))),
    gCoin.trans (fCoin.trans (eF.2.2.trans (dCoin.trans (cCoin.trans (bF.2.2.trans aCoin))))), ?_,
    s, hs, hValid, hComp, ?_, ?_, ?_⟩
  · have hg := (gKeep 77 (by decide)).trans ((fKeep 77 (by decide)).trans ((eKeep 77 (by decide)).trans dRank))
    simpa [Mem.setReg, Function.update] using hg
  · simpa [Mem.setReg, Function.update] using (gEarlier 40 (by decide) (by decide) (by decide)).trans b40
  · change g.mem.regs 0 = _
    exact gFactor
  · simpa [Mem.setReg, Function.update] using (gEarlier 56 (by decide) (by decide) (by decide)).trans b56

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

set_option maxHeartbeats 1100000 in
theorem countPackedFields_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 0 < r) (hrw : r ≤ w) (hfit : r * n ≤ w)
    (hguards : m.regs 0 = .word (BitVec.ofNat w (guards r n)))
    (hwidth : m.regs 2 = .word (BitVec.ofNat w r)) :
    let f := run junk countPackedFields ω ⟨0, m, .running⟩ 8
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 1 = .word (BitVec.ofNat w n) := by
  intro f
  by_cases he : n = 0
  · subst n
    simp [f, countPackedFields, run, Function.iterate_succ_apply', step, guards, pack, hguards,
      Mem.setReg, Function.update]
  · let W := BitVec.ofNat w
    have hw : 0 < w := hr.trans_le hrw
    have hn : 0 < n := Nat.pos_of_ne_zero he
    have hpow : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
    have hg : guards r n < 2 ^ w := by
      have hf := pack_bound r (List.replicate n (2 ^ (r - 1)))
        (fun i hi => (List.mem_replicate.mp hi).2.symm ▸ hpow)
      exact (show guards r n < 2 ^ (r * n) by simpa only [guards, List.length_replicate] using hf).trans_le
        (Nat.pow_le_pow_right (by decide) hfit)
    have hgpos : 0 < guards r n := by
      cases n with
      | zero => omega
      | succ n =>
        change 0 < 2 ^ r * guards r n + 2 ^ (r - 1)
        exact Nat.add_pos_right _ (Nat.two_pow_pos _)
    have hgNat : (W (guards r n)).toNat = guards r n := by simp [W, Nat.mod_eq_of_lt hg]
    have hgNZ : W (guards r n) ≠ 0#w := by
      intro h
      have he := congrArg BitVec.toNat h
      rw [hgNat] at he
      exact hgpos.ne' he
    have hlog := guards_log2 r n hr hn
    have ha : W (r * n - 1) + 1#w = W (r * n) := by
      dsimp only [W]
      rw [show 1#w = BitVec.ofNat w 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.mul_pos hr hn)]
    have hdiv : W (r * n) / W r = W n := by
      rw [word_udiv (hfit.trans_lt Nat.lt_two_pow_self) (hrw.trans_lt Nat.lt_two_pow_self),
        Nat.mul_comm r n, Nat.mul_div_cancel _ hr]
    dsimp only [W] at hgNZ hgNat ha hdiv
    simp [f, countPackedFields, run, Function.iterate_succ_apply', step, hguards, hwidth,
      Mem.setReg, Function.update, BinOp.eval, -BitVec.toNat_ofNat, -BitVec.toNat_udiv,
      hgNZ, hgNat, hlog, ha, hdiv]

private theorem prepareRawColumnInsertion_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (positions : List ℕ) (r p i : ℕ) (h : PositionRankReady m positions r)
    (hPos : m.regs 35 = .word (BitVec.ofNat w p)) (hRank : m.regs 77 = .word (BitVec.ofNat w i)) :
    run junk prepareRawColumnInsertion ω ⟨0, m, .running⟩ 5 =
      ⟨4, m.putWords 0 [pack r positions, r * i, r, p], .halted⟩ := by
  have hmul : BitVec.ofNat w r * BitVec.ofNat w i = BitVec.ofNat w (r * i) := BitVec.ofNat_mul_ofNat _ _
  simp [run, Function.iterate_succ_apply', step, prepareRawColumnInsertion, Mem.putWords, Mem.setReg,
    Function.update, h.positionsWord, h.fieldWidth, hPos, hRank, BinOp.eval, hmul]

attribute [local irreducible] run

set_option maxHeartbeats 1300000 in
theorem insertRawColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (positions : List ℕ) (r p : ℕ) (h : PositionRankReady m positions r)
    (hPos : m.regs 35 = .word (BitVec.ofNat w p))
    (hRank : m.regs 77 = .word (BitVec.ofNat w (positions.filter fun q => decide (q < p)).length))
    (hr : 0 < r) (hfit : r * (positions.length + 1) ≤ w)
    (hFitPositions : ∀ q ∈ positions, q < 2 ^ r) (hsort : positions.Pairwise (· ≤ ·)) :
    let f := run junk insertRawColumn ω ⟨0, m, .running⟩ 16
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 0 = .word (BitVec.ofNat w (pack r (positions.orderedInsert (· ≤ ·) p))) := by
  intro f
  let i := (positions.filter fun q => decide (q < p)).length
  let lo := positions.takeWhile (fun q => decide (q < p))
  let hi := positions.dropWhile (fun q => decide (q < p))
  have hcat : lo ++ hi = positions := List.takeWhile_append_dropWhile
  have hInserted : lo ++ p :: hi = positions.orderedInsert (· ≤ ·) p := by
    rw [List.orderedInsert_eq_take_drop (· ≤ ·) p positions]
    simp [lo, hi, Nat.not_le]
  have hL : lo.length = i := congrArg List.length (takeWhile_lt_filter p positions hsort)
  let a := run junk prepareRawColumnInsertion ω ⟨0, m, .running⟩ 5
  have ha : a = ⟨4, m.putWords 0 [pack r positions, r * i, r, p], .halted⟩ :=
    prepareRawColumnInsertion_state junk ω m positions r p i h hPos hRank
  let b := run junk insertPackedRow ω ⟨0, a.mem, .running⟩ 10
  have hFit : r * (lo ++ p :: hi).length ≤ w := by
    rw [hInserted, List.orderedInsert_length]
    exact hfit
  have hLo (q : ℕ) (hq : q ∈ lo) : q < 2 ^ r := hFitPositions q (hcat ▸ List.mem_append_left _ hq)
  have hHi (q : ℕ) (hq : q ∈ hi) : q < 2 ^ r := hFitPositions q (hcat ▸ List.mem_append_right _ hq)
  have hb : b.status = .halted ∧ b.mem.regs 0 = .word (BitVec.ofNat w (pack r (positions.orderedInsert (· ≤ ·) p))) ∧
      b.mem.heap = m.heap ∧ b.mem.next = m.next ∧ b.mem.coin = m.coin := by
    have he := insertPackedRow_correct junk ω m r lo hi p hr hFit hLo hHi
    dsimp only at he
    rw [hcat, hL, hInserted] at he
    dsimp only [b]
    rw [ha]
    exact he
  have aR : a.mem.regs 68 ≠ .word 0 := by rw [ha]; simpa [Mem.setReg, Function.update, Mem.putWords] using h.ret
  have trace : FragmentSequenceTrace junk ω 68 insertRawColumnStages 15 m b.mem :=
    .consChecked (by decide) (by decide) h.ret (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aR hb.1 (.nil _))
  have hf : f = ⟨(linkSequence 68 0 insertRawColumnStages).length, b.mem, .halted⟩ :=
    trace.halt junk ω 68
  rw [hf]
  exact ⟨rfl, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, hb.2.1⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private theorem loadRawColumnCount_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadRawColumnCount ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 0 (m.regs 72)).setReg 2 (m.regs 73), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadRawColumnCount, Mem.setReg, Function.update]

private theorem saveNextColumnCount_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (n : ℕ) (hn : m.regs 1 = .word (BitVec.ofNat w n)) :
    run junk saveNextColumnCount ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 4 (.word 1)).setReg 92 (.word (BitVec.ofNat w (n + 1))), .halted⟩ := by
  have h : BitVec.ofNat w n + 1#w = BitVec.ofNat w (n + 1) := (BitVec.ofNat_add _ _).symm
  simp [run, Function.iterate_succ_apply', step, saveNextColumnCount, Mem.setReg, Function.update,
    BinOp.eval, h, hn]

private theorem loadNewPositionMasks_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadNewPositionMasks ω ⟨0, m, .running⟩ 4 =
      ⟨3, ((m.setReg 70 (m.regs 0)).setReg 0 (m.regs 73)).setReg 1 (m.regs 92), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadNewPositionMasks, Mem.setReg, Function.update]

private theorem saveNewPositionMasks_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveNewPositionMasks ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 71 (m.regs 5)).setReg 72 (m.regs 6), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveNewPositionMasks, Mem.setReg, Function.update]

attribute [local irreducible] run

set_option maxHeartbeats 2000000 in
/-- Update the packed raw-position word and its rank constants, including
the transition from zero columns. The new column count is also saved. -/
theorem extendPositionTable_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (positions : List ℕ) (r p : ℕ) (h : PositionRankReady m positions r)
    (hp : m.regs 35 = .word (BitVec.ofNat w p))
    (hRank : m.regs 77 = .word (BitVec.ofNat w (positions.filter fun q => decide (q < p)).length))
    (hr : 0 < r) (hFit : r * (positions.length + 1) ≤ w)
    (hPosFields : ∀ q ∈ positions, q < 2 ^ r) (hsort : positions.Pairwise (· ≤ ·)) :
    let newPositions := positions.orderedInsert (· ≤ ·) p
    let out := run junk extendPositionTable ω ⟨0, m, .running⟩ 48
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      PositionRankReady out.mem newPositions r ∧ out.mem.regs 92 = .word (BitVec.ofNat w newPositions.length) := by
  intro newPositions out
  let W := BitVec.ofNat w
  let n := positions.length
  have hLen : newPositions.length = n + 1 := List.orderedInsert_length ..
  have hSplit: r * n + r ≤ w := by simpa only [Nat.mul_succ, n] using hFit
  have hrw : r ≤ w := by omega
  have hfitOld : r * n ≤ w := by omega
  let a := run junk loadRawColumnCount ω ⟨0, m, .running⟩ 3
  have ha : a = ⟨2, (m.setReg 0 (m.regs 72)).setReg 2 (m.regs 73), .halted⟩ :=
    loadRawColumnCount_state junk ω m
  have aG : a.mem.regs 0 = .word (W (guards r n)) := by
    rw [ha]; simpa [Mem.setReg, Function.update] using h.guardWord
  have aR : a.mem.regs 2 = .word (W r) := by
    rw [ha]; simpa [Mem.setReg, Function.update] using h.fieldWidth
  let b := run junk countPackedFields ω ⟨0, a.mem, .running⟩ 8
  obtain ⟨bH, bHeap, bNext, bCoin, bCount⟩ :=
    countPackedFields_correct junk ω a.mem r n hr hrw hfitOld aG aR
  have bKeep i (hi : 10 ≤ i) : b.mem.regs i = m.regs i := by
    rw [run_preserves_high junk ω (show writesBelow countPackedFields 10 = true by decide)
      ⟨0, a.mem, .running⟩ 8 i hi, ha]
    simp [Mem.setReg, Function.update, show i ≠ 0 by omega, show i ≠ 2 by omega]
  let c := run junk saveNextColumnCount ω ⟨0, b.mem, .running⟩ 3
  have hc : c = ⟨2, (b.mem.setReg 4 (.word 1)).setReg 92 (.word (W (n + 1))), .halted⟩ :=
    saveNextColumnCount_state junk ω b.mem n bCount
  have cKeep i (hi : 10 ≤ i) (h92 : i ≠ 92) : c.mem.regs i = m.regs i := by
    rw [hc]
    simpa [Mem.setReg, Function.update, h92, show i ≠ 4 by omega] using bKeep i hi
  have cCount : c.mem.regs 92 = .word (W (n + 1)) := by rw [hc]; simp [Mem.setReg]
  have cR : PositionRankReady c.mem positions r := by
    constructor
    · rw [cKeep _ (by decide) (by decide)]; exact h.positionsWord
    · rw [cKeep _ (by decide) (by decide)]; exact h.repeatWord
    · rw [cKeep _ (by decide) (by decide)]; exact h.guardWord
    · rw [cKeep _ (by decide) (by decide)]; exact h.fieldWidth
    · rw [cKeep _ (by decide) (by decide)]; exact h.ret
  let d := run junk insertRawColumn ω ⟨0, c.mem, .running⟩ 16
  obtain ⟨dH, dHeap, dNext, dCoin, dWord⟩ :=
    insertRawColumn_correct junk ω c.mem positions r p cR
      ((cKeep _ (by decide) (by decide)).trans hp) ((cKeep _ (by decide) (by decide)).trans hRank)
      hr hFit hPosFields hsort
  have dKeep i (hi : 10 ≤ i) : d.mem.regs i = c.mem.regs i :=
    run_preserves_high junk ω (show writesBelow insertRawColumn 10 = true by decide) ⟨0, c.mem, .running⟩ 16 i hi
  let e := run junk loadNewPositionMasks ω ⟨0, d.mem, .running⟩ 4
  have he : e = ⟨3, ((d.mem.setReg 70 (d.mem.regs 0)).setReg 0 (d.mem.regs 73)).setReg 1
      (d.mem.regs 92), .halted⟩ := loadNewPositionMasks_state junk ω d.mem
  have eKeep i (hi : 10 ≤ i) (h70 : i ≠ 70) : e.mem.regs i = d.mem.regs i := by
    rw [he]; simp [Mem.setReg, Function.update, h70, show i ≠ 0 by omega, show i ≠ 1 by omega]
  have dR : d.mem.regs 73 = .word (W r) := (dKeep _ (by decide)).trans cR.fieldWidth
  have dCount : d.mem.regs 92 = .word (W (n + 1)) := (dKeep _ (by decide)).trans cCount
  let f := run junk makeFieldMasks ω ⟨0, e.mem, .running⟩ 10
  have fSpec : f.status = .halted ∧ f.mem.regs 5 = .word (W (ones r (n + 1))) ∧
      f.mem.regs 6 = .word (W (guards r (n + 1))) ∧ f.mem.heap = d.mem.heap ∧
      f.mem.next = d.mem.next ∧ f.mem.coin = d.mem.coin := by
    dsimp only [f]
    rw [he, dR, dCount]
    exact makeFieldMasks_correct junk ω (d.mem.setReg 70 (d.mem.regs 0)) r (n + 1) hr hrw hFit
  obtain ⟨fH, fOnes, fGuard, fHeap, fNext, fCoin⟩ := fSpec
  have fKeep i (hi : 10 ≤ i) : f.mem.regs i = e.mem.regs i :=
    run_preserves_high junk ω (show writesBelow makeFieldMasks 10 = true by decide) ⟨0, e.mem, .running⟩ 10 i hi
  let g := run junk saveNewPositionMasks ω ⟨0, f.mem, .running⟩ 3
  have hg : g = ⟨2, (f.mem.setReg 71 (f.mem.regs 5)).setReg 72 (f.mem.regs 6), .halted⟩ :=
    saveNewPositionMasks_state junk ω f.mem
  have gKeep i (h71 : i ≠ 71) (h72 : i ≠ 72) : g.mem.regs i = f.mem.regs i := by
    rw [hg]; simp [Mem.setReg, Function.update, h71, h72]
  have aRet : a.mem.regs 68 ≠ .word 0 := by rw [ha]; simpa [Mem.setReg, Function.update] using h.ret
  have bRet : b.mem.regs 68 ≠ .word 0 := by rw [bKeep _ (by decide)]; exact h.ret
  have dRet : d.mem.regs 68 ≠ .word 0 := by rw [dKeep _ (by decide)]; exact cR.ret
  have eRet : e.mem.regs 68 ≠ .word 0 := by rw [eKeep _ (by decide) (by decide)]; exact dRet
  have fRet : f.mem.regs 68 ≠ .word 0 := by rw [fKeep _ (by decide)]; exact eRet
  have gReady : PositionRankReady g.mem newPositions r := by
    constructor
    · rw [gKeep _ (by decide) (by decide), fKeep _ (by decide), he]
      simpa [Mem.setReg, Function.update] using dWord
    · rw [hg, hLen]
      simpa [Mem.setReg, Function.update] using fOnes
    · rw [hg, hLen]
      simpa [Mem.setReg, Function.update] using fGuard
    · rw [gKeep _ (by decide) (by decide), fKeep _ (by decide), eKeep _ (by decide) (by decide)]
      exact dR
    · rw [gKeep _ (by decide) (by decide)]; exact fRet
  have trace : FragmentSequenceTrace junk ω 68 extendPositionTableStages 47 m g.mem :=
    .consChecked (by decide) (by decide) h.ret (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc)
          (.consChecked (by decide) (by decide) cR.ret dH
            (.consChecked (by decide) (by decide) dRet (congrArg Config.status he)
              (.consChecked (by decide) (by decide) eRet fH
                (.consChecked (by decide) (by decide) fRet (congrArg Config.status hg) (.nil _)))))))
  have hOut : out = ⟨(linkSequence 68 0 extendPositionTableStages).length, g.mem, .halted⟩ :=
    trace.halt junk ω 68
  have aF : a.mem.heap = m.heap ∧ a.mem.next = m.next ∧ a.mem.coin = m.coin := by
    rw [ha]; exact ⟨rfl, rfl, rfl⟩
  have cF : c.mem.heap = b.mem.heap ∧ c.mem.next = b.mem.next ∧ c.mem.coin = b.mem.coin := by
    rw [hc]; exact ⟨rfl, rfl, rfl⟩
  have gF : g.mem.heap = f.mem.heap ∧ g.mem.next = f.mem.next ∧ g.mem.coin = f.mem.coin := by
    rw [hg]; exact ⟨rfl, rfl, rfl⟩
  rw [hOut]
  refine ⟨rfl, gF.1.trans (fHeap.trans (dHeap.trans (cF.1.trans (bHeap.trans aF.1)))),
    gF.2.1.trans (fNext.trans (dNext.trans (cF.2.1.trans (bNext.trans aF.2.1)))),
    gF.2.2.trans (fCoin.trans (dCoin.trans (cF.2.2.trans (bCoin.trans aF.2.2)))), gReady, ?_⟩
  rw [hLen, gKeep _ (by decide) (by decide), fKeep _ (by decide), eKeep _ (by decide) (by decide)]
  exact dCount

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The collector for a changed column count is a repeated-bit word
shifted by the new count minus one. Its preparation is independent of
the previous collector and uses the same geometric mask formula. -/
theorem collector_eq_shifted_ones (r n : ℕ) (hr : 0 < r) :
    collector r n = ones (r - 1) n <<< (n - 1) := by
  rw [collector, ones_range, Nat.shiftLeft_eq, Finset.sum_mul]
  calc
    (∑ j ∈ Finset.range n, 2 ^ (r * (n - 1 - j) + j)) =
        ∑ j ∈ Finset.range n, 2 ^ (r * (n - 1 - (n - 1 - j)) + (n - 1 - j)) :=
      (Finset.sum_range_reflect (fun j => (2 : ℕ) ^ (r * (n - 1 - j) + j)) n).symm
    _ = ∑ j ∈ Finset.range n, 2 ^ ((r - 1) * j) * 2 ^ (n - 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : n - 1 - (n - 1 - j) = j := by omega
      have ht : r * j = (r - 1) * j + j := by
        calc
          _ = ((r - 1) + 1) * j := by rw [Nat.sub_add_cancel hr]
          _ = _ := by simp [Nat.add_mul]
      rw [he, ht, ← pow_add]
      congr 1
      omega

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private theorem exactRepeatedWordDivision {w : ℕ} (r n : ℕ) (hr : 0 < r)
    (hrw : r ≤ w) (hfit : r * n ≤ w) :
    BitVec.ofNat w (2 ^ (r * n) - 1) / BitVec.ofNat w (2 ^ r - 1) = BitVec.ofNat w (ones r n) := by
  let num := (2 : ℕ) ^ (r * n) - 1
  let den := (2 : ℕ) ^ r - 1
  have hnum : num < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) hfit)
  have hden : den < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) hrw)
  have hquot : num / den < 2 ^ w := (Nat.div_le_self _ _).trans_lt hnum
  have he : ones r n = num / den := (repeat_word_division r n hr).symm
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat w num / BitVec.ofNat w den).toNat = _
  rw [he]
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnum, Nat.mod_eq_of_lt hden,
    Nat.mod_eq_of_lt hquot]

set_option maxHeartbeats 1400000 in
theorem refreshProjectionMetadata_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (r n : ℕ) (hr : 1 < r) (hn : 0 < n) (hrw : r ≤ w) (hfit : r * n ≤ w)
    (hwidth : m.regs 0 = .word (BitVec.ofNat w r)) (hcount : m.regs 1 = .word (BitVec.ofNat w n)) :
    let W := BitVec.ofNat w
    let f := run junk refreshProjectionMetadata ω ⟨0, m, .running⟩ 20
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.regs 5 = .word (W (ones r n)) ∧ f.mem.regs 9 = .word (W (collector r n)) ∧
      f.mem.regs 10 = .word (W (r * (n - 1))) ∧ f.mem.regs 11 = .word (W (2 ^ n - 1)) := by
  intro W f
  have hw : 0 < w := (show 0 < r by omega).trans_le hrw
  have hOne := Nat.one_lt_two_pow hw.ne'
  have hN : n ≤ w := (show n ≤ r * n by simpa using Nat.mul_le_mul_right n (show 1 ≤ r by omega)).trans hfit
  have hLite : (r - 1) * n ≤ w := (Nat.mul_le_mul_right n (Nat.sub_le r 1)).trans hfit
  have hDiff : r - 1 ≤ w := (Nat.sub_le r 1).trans hrw
  have hmul1 : W r * W n = W (r * n) := BitVec.ofNat_mul_ofNat _ _
  have hmul2 : W (r - 1) * W n = W ((r - 1) * n) := BitVec.ofNat_mul_ofNat _ _
  have hmul3 : W r * W (n - 1) = W (r * (n - 1)) := BitVec.ofNat_mul_ofNat _ _
  have mask (p : ℕ) (hp : p ≤ w) : (1#w <<< (W p).toNat) - 1#w = W (2 ^ p - 1) :=
    word_mask w p hw (hp.trans_lt Nat.lt_two_pow_self)
  have sub (p : ℕ) (hp : 0 < p) : W p - 1#w = W (p - 1) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ hOne hp
  have hd1 := exactRepeatedWordDivision r n (by omega) hrw hfit
  have hd2 := exactRepeatedWordDivision (r - 1) n (by omega) hDiff hLite
  have hcollect : W (ones (r - 1) n) <<< (W (n - 1)).toNat = W (collector r n) := by
    rw [word_shl w _ _ (((Nat.sub_le n 1).trans hN).trans_lt Nat.lt_two_pow_self),
      collector_eq_shifted_ones r n (by omega)]
  dsimp only [W] at hmul1 hmul2 hmul3 mask sub hcollect
  simp [f, run, Function.iterate_succ_apply', step, refreshProjectionMetadata, hwidth, hcount,
    Mem.setReg, Function.update, BinOp.eval, -BitVec.ofNat_pow, -BitVec.toNat_ofNat,
    -BitVec.toNat_udiv, -BitVec.toNat_mul, -BitVec.toNat_sub]
  rw [hmul1, mask _ hfit, mask _ hrw, hd1, sub r (by omega), hmul2,
    mask _ hLite, mask _ hDiff, hd2, sub n hn, hcollect, hmul3, mask _ hN]
  exact ⟨rfl, rfl, rfl, rfl⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Projection fields in the registers used to write a node header. -/
structure StagedProjectionHeader {w : ℕ} (m : Mem w) (L : ProjectionLayout) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)

private def factorWordWrites : List ℕ := List.range 20 ++ [40, 45, 56, 74, 75, 76, 77, 78, 79, 90]
private def positionTableWrites : List ℕ := List.range 10 ++ [70, 71, 72, 92]

private theorem loadProjectionCountConstants_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadProjectionCountConstants ω ⟨0, m, .running⟩ 3 =
      ⟨2, (m.setReg 0 (m.regs 88)).setReg 1 (m.regs 92), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadProjectionCountConstants, Mem.setReg, Function.update]

private theorem saveProjectionCountConstants_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk saveProjectionCountConstants ω ⟨0, m, .running⟩ 5 =
      ⟨4, (((m.setReg 47 (m.regs 5)).setReg 48 (m.regs 9)).setReg 49 (m.regs 10)).setReg
        50 (m.regs 11), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, saveProjectionCountConstants, Mem.setReg, Function.update]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2900000 in
/-- Repair all projection fields after introducing a new significant
bit, including the ordered positions used for later raw-rank queries. -/
theorem repairNovelProjectionDescriptor_correct {w : ℕ}
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (p width k posWidth : ℕ)
    (hV : L.Valid w) (hFull : L.Complete) (hp : p / L.blockWidth < 2 * L.pairs)
    (hFresh : L.mask.testBit p = false) (hk : 2 ≤ k) (h : NovelFactorInputs m L p width k posWidth)
    (hStage : StagedProjectionHeader m L) (hRet : m.regs 93 ≠ .word 0)
    (hWidth : width ≤ w) (hFit : width * (k ^ 2 / 2) ≤ w) (hOffset : L.bitOffset ≤ width - 1)
    (hMax : k ^ 2 / 2 ≤ L.maxShift + 1) (hCard : (bitSupport (L.mask ||| 2 ^ p)).card ≤ k)
    (hPos : 0 < posWidth) (hPosW : posWidth ≤ w)
    (hPosFit : posWidth * (L.positions.length + 1) ≤ w)
    (hBound : 2 * L.blockWidth * L.pairs < 2 ^ (posWidth - 1))
    (hPosFields : ∀ q ∈ L.positions, q < 2 ^ (posWidth - 1))
    (hNewFit : L.flagsWidth * (L.positions.length + 1) ≤ w) (hCount : L.positions.length + 1 ≤ L.flagsWidth) :
    let W := BitVec.ofNat w
    let out := run junk repairNovelProjectionDescriptor ω ⟨0, m, .running⟩ 289
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 77 = .word (W (L.positions.filter fun q => decide (q < p)).length) ∧
      ∃ s < k ^ 2 / 2, let R := (L.reset p s).addPosition p
        R.Valid w ∧ R.Complete ∧ StagedProjectionHeader out.mem R ∧ PositionRankReady out.mem R.positions posWidth := by
  intro W out
  let a := run junk repairNovelFactorWords ω ⟨0, m, .running⟩ 212
  have hOldPos : posWidth * L.positions.length ≤ w := by rw [Nat.mul_succ] at hPosFit; omega
  obtain ⟨aH, aHeap, aNext, aCoin, aRank, s, hs, hValid, hComp, aShift, aFactors, aMask⟩ :=
    repairNovelFactorWords_correct junk ω m L p width k posWidth hV hFull hp hFresh hk h
      hWidth hFit hOffset hMax hCard hPos hPosW hOldPos hBound hPosFields hNewFit hCount
  let R := (L.reset p s).addPosition p
  have hNL : R.positions.length = L.positions.length + 1 := List.orderedInsert_length ..
  have aKeep i (hi : i ∉ factorWordWrites) : a.mem.regs i = m.regs i :=
    run_preserves_outside junk ω (show writesAmong repairNovelFactorWords factorWordWrites = true by decide)
      ⟨0, m, .running⟩ 212 i hi
  have aPos : PositionRankReady a.mem L.positions posWidth := by
    constructor
    · rw [aKeep _ (by decide)]; exact h.positions.positionsWord
    · rw [aKeep _ (by decide)]; exact h.positions.repeatWord
    · rw [aKeep _ (by decide)]; exact h.positions.guardWord
    · rw [aKeep _ (by decide)]; exact h.positions.fieldWidth
    · rw [aKeep _ (by decide)]; exact h.positions.ret
  let b := run junk extendPositionTable ω ⟨0, a.mem, .running⟩ 48
  obtain ⟨bH, bHeap, bNext, bCoin, bPos, bCount⟩ :=
    extendPositionTable_correct junk ω a.mem L.positions posWidth p aPos
      ((aKeep _ (by decide)).trans h.bit) aRank hPos hPosFit
      (fun q hq => (hPosFields q hq).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
      (hFull.sorted.imp (fun he => he.le))
  have bKeep i (hi : i ∉ positionTableWrites) : b.mem.regs i = a.mem.regs i :=
    run_preserves_outside junk ω (show writesAmong extendPositionTable positionTableWrites = true by decide)
      ⟨0, a.mem, .running⟩ 48 i hi
  have bWidth : b.mem.regs 88 = .word (W L.flagsWidth) := (bKeep _ (by decide)).trans
    ((aKeep _ (by decide)).trans h.factorWidth)
  let c := run junk loadProjectionCountConstants ω ⟨0, b.mem, .running⟩ 3
  have hc : c = ⟨2, (b.mem.setReg 0 (b.mem.regs 88)).setReg 1 (b.mem.regs 92), .halted⟩ :=
    loadProjectionCountConstants_state junk ω b.mem
  have cWidth : c.mem.regs 0 = .word (W L.flagsWidth) := by rw [hc]; simpa [Mem.setReg, Function.update] using bWidth
  have cCount : c.mem.regs 1 = .word (W R.positions.length) := by
    rw [hc]
    change b.mem.regs 92 = _
    exact bCount
  let d := run junk refreshProjectionMetadata ω ⟨0, c.mem, .running⟩ 20
  have hFW : 1 < L.flagsWidth := by
    have he := hV.block_pos
    have hf := hV.packed_fit
    have hg := hV.offset_lt
    omega
  have hNPos : 0 < R.positions.length := by rw [hNL]; omega
  have hNewFit' : L.flagsWidth * R.positions.length ≤ w := by rw [hNL]; exact hNewFit
  obtain ⟨dH, dHeap, dNext, dCoin, dRepeat, dCollector, dSlide, dMask⟩ :=
    refreshProjectionMetadata_correct junk ω c.mem L.flagsWidth R.positions.length hFW hNPos hV.flags_fit
      hNewFit' cWidth cCount
  have dKeep i (hi : 12 ≤ i) : d.mem.regs i = b.mem.regs i := by
    have he := run_preserves_high junk ω (show writesBelow refreshProjectionMetadata 12 = true by decide)
      ⟨0, c.mem, .running⟩ 20 i hi
    change d.mem.regs i = c.mem.regs i at he
    rw [he, hc]
    simp [Mem.setReg, Function.update, show i ≠ 0 by omega, show i ≠ 1 by omega]
  let e := run junk saveProjectionCountConstants ω ⟨0, d.mem, .running⟩ 5
  have he : e = ⟨4, (((d.mem.setReg 47 (d.mem.regs 5)).setReg 48 (d.mem.regs 9)).setReg 49
      (d.mem.regs 10)).setReg 50 (d.mem.regs 11), .halted⟩ := saveProjectionCountConstants_state junk ω d.mem
  have eKeep i (hi : 12 ≤ i) (hSpan : i < 47 ∨ 50 < i) : e.mem.regs i = b.mem.regs i := by
    rw [he]
    simpa [Mem.setReg, Function.update, show i ≠ 47 by omega, show i ≠ 48 by omega,
      show i ≠ 49 by omega, show i ≠ 50 by omega] using dKeep i hi
  have eFirst : WordBundle e.mem 40 R.firstWords := by
    intro i hi
    have hi5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [eKeep _ (by omega) (by omega), bKeep _ (by simp [positionTableWrites]; omega)]
    cases i with
    | zero =>
      rw [Nat.add_zero]
      have hFirst0 := R.firstWord_eq_shiftWord
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hFirst0
      rw [Option.some.inj hFirst0]
      exact aShift
    | succ i =>
      rw [aKeep _ (by simp [factorWordWrites]; omega)]
      have hlo : i + 1 < L.firstWords.length := by simpa [ProjectionLayout.firstWords] using hi
      have hRead := hStage.first (i + 1) hlo
      change m.regs (40 + (i + 1)) = _ at hRead
      exact hRead
  have eSecond : WordBundle e.mem 45 R.secondWords := by
    intro i hi
    have hi6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    interval_cases i
    · rw [eKeep _ (by decide) (by decide), bKeep _ (by decide)]
      have hSecond0 := R.reorderHead_eq
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hSecond0
      rw [Option.some.inj hSecond0]
      exact aFactors
    · rw [eKeep _ (by decide) (by decide), bKeep _ (by decide), aKeep _ (by decide)]
      exact hStage.second 1 (by simp [ProjectionLayout.secondWords])
    · rw [he]
      simp only [Mem.setReg, Function.update, ProjectionLayout.secondWords, List.getElem_cons_succ, List.getElem_cons_zero]
      norm_num
      exact dRepeat
    · rw [he]
      have he' : ((((d.mem.setReg 47 (d.mem.regs 5)).setReg 48 (d.mem.regs 9)).setReg 49
            (d.mem.regs 10)).setReg 50 (d.mem.regs 11)).regs 48 = d.mem.regs 9 := by
        simp [Mem.setReg, Function.update]
      exact he'.trans dCollector
    · rw [he]
      have he' : ((((d.mem.setReg 47 (d.mem.regs 5)).setReg 48 (d.mem.regs 9)).setReg 49
            (d.mem.regs 10)).setReg 50 (d.mem.regs 11)).regs 49 = d.mem.regs 10 := by
        simp [Mem.setReg, Function.update]
      exact he'.trans dSlide
    · rw [he]
      change d.mem.regs 11 = _
      exact dMask
  have eMask : e.mem.regs 56 = .word (W R.mask) :=
    (eKeep _ (by decide) (by decide)).trans ((bKeep _ (by decide)).trans aMask)
  have ePos : PositionRankReady e.mem R.positions posWidth := by
    constructor
    · rw [eKeep _ (by decide) (by decide)]; exact bPos.positionsWord
    · rw [eKeep _ (by decide) (by decide)]; exact bPos.repeatWord
    · rw [eKeep _ (by decide) (by decide)]; exact bPos.guardWord
    · rw [eKeep _ (by decide) (by decide)]; exact bPos.fieldWidth
    · rw [eKeep _ (by decide) (by decide)]; exact bPos.ret
  have aRet : a.mem.regs 93 ≠ .word 0 := by rw [aKeep _ (by decide)]; exact hRet
  have bRet : b.mem.regs 93 ≠ .word 0 := by rw [bKeep _ (by decide)]; exact aRet
  have cRet : c.mem.regs 93 ≠ .word 0 := by rw [hc]; simpa [Mem.setReg, Function.update] using bRet
  have dRet : d.mem.regs 93 ≠ .word 0 := by rw [dKeep _ (by decide)]; exact bRet
  have trace : FragmentSequenceTrace junk ω 93 novelDescriptorStages 288 m e.mem :=
    .consChecked (by decide) (by decide) hRet aH
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc)
          (.consChecked (by decide) (by decide) cRet dH
            (.consChecked (by decide) (by decide) dRet (congrArg Config.status he) (.nil _)))))
  have hOut : out = ⟨(linkSequence 93 0 novelDescriptorStages).length, e.mem, .halted⟩ :=
    trace.halt junk ω 93
  have cFrame : c.mem.heap = b.mem.heap ∧ c.mem.next = b.mem.next ∧ c.mem.coin = b.mem.coin := by
    rw [hc]; exact ⟨rfl, rfl, rfl⟩
  have eFrame : e.mem.heap = d.mem.heap ∧ e.mem.next = d.mem.next ∧ e.mem.coin = d.mem.coin := by
    rw [he]; exact ⟨rfl, rfl, rfl⟩
  rw [hOut]
  exact ⟨rfl, eFrame.1.trans (dHeap.trans (cFrame.1.trans (bHeap.trans aHeap))),
    eFrame.2.1.trans (dNext.trans (cFrame.2.1.trans (bNext.trans aNext))),
    eFrame.2.2.trans (dCoin.trans (cFrame.2.2.trans (bCoin.trans aCoin))),
    (eKeep _ (by decide) (by decide)).trans ((bKeep _ (by decide)).trans aRank),
    s, hs, hValid, hComp, ⟨eFirst, eSecond, eMask⟩, ePos⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def stagedProjectionMem {w : ℕ} (m : Mem w) (L : ProjectionLayout) (key : ℕ) : Mem w :=
  let a := m.putWords 10 (L.firstWords ++ L.secondWords)
  ((a.setReg 26 (.word (BitVec.ofNat w L.mask))).setReg 28 (.word (BitVec.ofNat w key))).setReg 30 (.word 1)

private theorem loadStagedProjection_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (key : ℕ) (h : StagedProjectionHeader m L)
    (hKey : m.regs 37 = .word (BitVec.ofNat w key)) :
    run junk loadStagedProjection ω ⟨0, m, .running⟩ 15 =
      ⟨14, stagedProjectionMem m L key, .halted⟩ := by
  have h0 := h.first 0 (by simp [ProjectionLayout.firstWords])
  have h1 := h.first 1 (by simp [ProjectionLayout.firstWords])
  have h2 := h.first 2 (by simp [ProjectionLayout.firstWords])
  have h3 := h.first 3 (by simp [ProjectionLayout.firstWords])
  have h4 := h.first 4 (by simp [ProjectionLayout.firstWords])
  have h5 := h.second 0 (by simp [ProjectionLayout.secondWords])
  have h6 := h.second 1 (by simp [ProjectionLayout.secondWords])
  have h7 := h.second 2 (by simp [ProjectionLayout.secondWords])
  have h8 := h.second 3 (by simp [ProjectionLayout.secondWords])
  have h9 := h.second 4 (by simp [ProjectionLayout.secondWords])
  have h10 := h.second 5 (by simp [ProjectionLayout.secondWords])
  simp [ProjectionLayout.firstWords, ProjectionLayout.secondWords] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp [run, Function.iterate_succ_apply', step, loadStagedProjection, stagedProjectionMem, Mem.setReg, Function.update,
    Mem.putWords, ProjectionLayout.firstWords, ProjectionLayout.secondWords, h0, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h.mask, hKey]

private theorem storeProjectedWitness_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk storeProjectedWitness ω ⟨0, m, .running⟩ 2 = ⟨1, m.setReg 80 (m.regs 0), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, storeProjectedWitness]

attribute [local irreducible] run

set_option maxHeartbeats 1450000 in
theorem projectRepairedWitness_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (key : ℕ) (hV : L.Valid w) (h : StagedProjectionHeader m L)
    (hKey : m.regs 37 = .word (BitVec.ofNat w key)) (hRet : m.regs 93 ≠ .word 0) :
    let out := run junk projectRepairedWitness ω ⟨0, m, .running⟩ 52
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 80 = .word (BitVec.ofNat w (FusionTrie.project L.positions key.testBit)) := by
  intro out
  let a := run junk loadStagedProjection ω ⟨0, m, .running⟩ 15
  let words := L.firstWords ++ L.secondWords
  let pre := m.putWords 10 words
  let aMem := stagedProjectionMem m L key
  have ha : a = ⟨14, aMem, .halted⟩ := loadStagedProjection_state junk ω m L key h hKey
  have hLen : words.length = 11 := by simp [words, ProjectionLayout.firstWords, ProjectionLayout.secondWords]
  have aLow i (hi : i ≤ 20) : a.mem.regs i = pre.regs i := by
    rw [ha]
    simp [aMem, stagedProjectionMem, pre, words, Mem.setReg, Function.update, show i ≠ 26 by omega,
      show i ≠ 28 by omega, show i ≠ 30 by omega]
  have hw : 0 < w := ((Nat.zero_le L.bitOffset).trans_lt hV.offset_lt).trans_le hV.flags_fit
  have aReady : ProjectionReady a.mem L key := by
    constructor
    · intro i hi
      have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [aLow _ (by omega)]
      have hRead := Mem.putWords_at m 10 words i (by omega)
      simpa only [words, pre, List.getElem_append_left hi] using hRead
    · intro i hi
      have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      have h5 : L.firstWords.length = 5 := by simp [ProjectionLayout.firstWords]
      rw [aLow _ (by omega), show 15 + i = 10 + (5 + i) by omega]
      have hRead := Mem.putWords_at m 10 words (5 + i) (by omega)
      have hLen' : L.firstWords.length ≤ 5 + i := by omega
      dsimp only [words] at hRead
      rw [List.getElem_append_right hLen'] at hRead
      simpa only [pre, words, h5, show 5 + i - 5 = i by omega] using hRead
    · rw [ha]; simp [aMem, stagedProjectionMem, Mem.setReg, Function.update]
    · rw [ha]; simp [aMem, stagedProjectionMem, Mem.setReg, Function.update]
    · rw [ha]; simp [aMem, stagedProjectionMem, Mem.setReg, Function.update, hw.ne']
  let b := run junk projectKey ω ⟨0, a.mem, .running⟩ 34
  obtain ⟨bH, bResult, bHeap, bNext, bCoin⟩ := projectKey_correct junk ω a.mem L key hV aReady
  let c := run junk storeProjectedWitness ω ⟨0, b.mem, .running⟩ 2
  have hc : c = ⟨1, b.mem.setReg 80 (b.mem.regs 0), .halted⟩ := storeProjectedWitness_state junk ω b.mem
  have aRet : a.mem.regs 93 ≠ .word 0 := by
    have he := run_preserves_high junk ω (show writesBelow loadStagedProjection 35 = true by decide)
      ⟨0, m, .running⟩ 15 93 (by decide)
    change a.mem.regs 93 = m.regs 93 at he
    rw [he]; exact hRet
  have bRet : b.mem.regs 93 ≠ .word 0 := by
    have he := run_preserves_high junk ω projectKey_low ⟨0, a.mem, .running⟩ 34 93 (by decide)
    change b.mem.regs 93 = a.mem.regs 93 at he
    rw [he]; exact aRet
  have trace : FragmentSequenceTrace junk ω 93 stagedWitnessStages 51 m c.mem :=
    .consChecked (by decide) (by decide) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc) (.nil _)))
  have hOut : out = ⟨(linkSequence 93 0 stagedWitnessStages).length, c.mem, .halted⟩ := trace.halt junk ω 93
  have aF : a.mem.heap = m.heap ∧ a.mem.next = m.next ∧ a.mem.coin = m.coin := by
    rw [ha]; simp [aMem, stagedProjectionMem, Mem.setReg]
  rw [hOut, hc]
  refine ⟨rfl, bHeap.trans aF.1, bNext.trans aF.2.1, bCoin.trans aF.2.2, ?_⟩
  change b.mem.regs 0 = _
  exact bResult

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Count-dependent selector constants for the fixed node capacity.
They are reused on each repair while the capacity stays fixed. -/
structure ProjectionSelectorWords {w : ℕ} (m : Mem w) (width count : ℕ) : Prop where
  widthWord : m.regs 95 = .word (BitVec.ofNat w width)
  repeatWord : m.regs 96 = .word (BitVec.ofNat w (ones width count))
  guardWord : m.regs 97 = .word (BitVec.ofNat w (guards width count))
  weights : m.regs 98 = .word (BitVec.ofNat w (shiftWeights width count))

private noncomputable def afterPrepareNovelDescriptor {w : ℕ} (m : Mem w) (L : ProjectionLayout) (keys : List ℕ)
    (rowWidth p width n : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := m.putWords 100 (fixedMatchWords keys L.positions rowWidth)
  let b := (((a.setReg 81 (m.regs 5)).setReg 82 (m.regs 6)).setReg 86 (.word (W L.blockWidth))).setReg
    87 (.word (W L.bitOffset))
  let c := b.putWords 20 [L.mask, projectionShiftWord L, L.blockWidth]
  let d := ((((c.setReg 1 (.word 2)).setReg 2 (.word (W (2 * L.blockWidth)))).setReg
    23 (.word (W (L.pairs - 1)))).setReg 3 (.word 1)).setReg 23 (.word (W L.pairs))
  let e := d.putWords 24 [p, evenBlockMask L.blockWidth L.pairs, 2 * L.blockWidth * (L.pairs - 1),
    2 ^ (2 * L.blockWidth) - 1, width, ones width n, guards width n, shiftWeights width n]
  (((e.setReg 89 (.word 1)).setReg 91 (.word 1)).setReg 93 (.word 1)).setReg 33 (.word 1)

set_option maxHeartbeats 2200000 in
private theorem prepareNovelDescriptor_state {w : ℕ}
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys : List ℕ) (rowWidth p width n : ℕ) (hV : L.Valid w)
    (hStage : StagedProjectionHeader m L) (hRows : WordBundle m 21 (fixedMatchWords keys L.positions rowWidth))
    (hp : m.regs 35 = .word (BitVec.ofNat w p)) (hSel : ProjectionSelectorWords m width n) :
    run junk prepareNovelDescriptor ω ⟨0, m, .running⟩ 30 =
      ⟨29, afterPrepareNovelDescriptor m L keys rowWidth p width n, .halted⟩ := by
  let W := BitVec.ofNat w
  let b := L.blockWidth
  let span := 2 * b
  let off := span * (L.pairs - 1)
  have hSpan : span ≤ w := by
    have hm := Nat.mul_le_mul_left span (show 1 ≤ L.pairs from hV.pairs_pos)
    exact (by simpa only [Nat.mul_one] using hm : span ≤ span * L.pairs).trans hV.input_fit
  have hOff : off ≤ w := (Nat.mul_le_mul_left span (Nat.sub_le L.pairs 1)).trans hV.input_fit
  have hMul : 2#w * W b = W span := BitVec.ofNat_mul_ofNat _ _
  have hDiv : W off / W span = W (L.pairs - 1) := by
    rw [word_udiv (hOff.trans_lt Nat.lt_two_pow_self) (hSpan.trans_lt Nat.lt_two_pow_self)]
    change W (span * (L.pairs - 1) / span) = _
    rw [Nat.mul_comm span, Nat.mul_div_cancel _ (Nat.mul_pos (by decide) hV.block_pos)]
  have hAdd : W (L.pairs - 1) + 1#w = W L.pairs := by
    dsimp only [W]
    rw [show 1#w = BitVec.ofNat w 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel hV.pairs_pos]
  have h0 := hStage.first 0 (by simp [ProjectionLayout.firstWords])
  have h1 := hStage.first 1 (by simp [ProjectionLayout.firstWords])
  have h2 := hStage.first 2 (by simp [ProjectionLayout.firstWords])
  have h3 := hStage.first 3 (by simp [ProjectionLayout.firstWords])
  have h4 := hStage.first 4 (by simp [ProjectionLayout.firstWords])
  have h5 := hStage.second 1 (by simp [ProjectionLayout.secondWords])
  have r0 := hRows 0 (by simp [fixedMatchWords])
  have r1 := hRows 1 (by simp [fixedMatchWords])
  have r2 := hRows 2 (by simp [fixedMatchWords])
  have r3 := hRows 3 (by simp [fixedMatchWords])
  have r4 := hRows 4 (by simp [fixedMatchWords])
  have hShift : m.regs 40 = .word (W (projectionShiftWord L)) := by
    have hs := L.firstWord_eq_shiftWord
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [ProjectionLayout.firstWords])] at hs
    rw [show 40 = 40 + 0 from rfl, h0, Option.some.inj hs]
    rfl
  simp [ProjectionLayout.firstWords, ProjectionLayout.secondWords] at h1 h2 h3 h4 h5
  simp [fixedMatchWords] at r0 r1 r2 r3 r4
  dsimp only [b, W, span, off] at hMul hDiv hAdd hShift
  simp [run, Function.iterate_succ_apply', step, prepareNovelDescriptor, afterPrepareNovelDescriptor,
    fixedMatchWords, Mem.setReg, Mem.putWords, Function.update, BinOp.eval, hStage.mask, hShift, h1, h2, h3, h4, h5,
    r0, r1, r2, r3, r4, hSel.widthWord, hSel.repeatWord, hSel.guardWord, hSel.weights, hp]
  rw [hMul, hDiv, hAdd]

attribute [local irreducible] run

set_option maxHeartbeats 2100000 in
theorem prepareNovelDescriptor_correct {w : ℕ}
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys : List ℕ) (rowWidth p width k posWidth : ℕ) (hV : L.Valid w)
    (hStage : StagedProjectionHeader m L) (hRows : WordBundle m 21 (fixedMatchWords keys L.positions rowWidth))
    (hp : m.regs 35 = .word (BitVec.ofNat w p)) (hSel : ProjectionSelectorWords m width (k ^ 2 / 2))
    (hPos : PositionRankReady m L.positions posWidth) (hWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth))
    (hRet : m.regs 32 ≠ .word 0) :
    let out := run junk prepareNovelDescriptor ω ⟨0, m, .running⟩ 30
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      NovelFactorInputs out.mem L p width k posWidth ∧ StagedProjectionHeader out.mem L ∧
      WordBundle out.mem 100 (fixedMatchWords keys L.positions rowWidth) ∧
      out.mem.regs 81 = m.regs 5 ∧ out.mem.regs 82 = m.regs 6 ∧
      out.mem.regs 93 ≠ .word 0 ∧ out.mem.regs 33 ≠ .word 0 := by
  intro out
  let n := k ^ 2 / 2
  let a := afterPrepareNovelDescriptor m L keys rowWidth p width n
  have hOut : out = ⟨29, a, .halted⟩ := prepareNovelDescriptor_state junk ω m L keys rowWidth p width n hV hStage hRows hp hSel
  have hw : 0 < w := ((Nat.zero_le L.bitOffset).trans_lt hV.offset_lt).trans_le hV.flags_fit
  have aKeep i (hi : i ∉ [1, 2, 3, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33,
      81, 82, 86, 87, 89, 91, 93, 100, 101, 102, 103, 104]) : a.regs i = m.regs i := by
    have he := run_preserves_outside junk ω
      (show writesAmong prepareNovelDescriptor [1, 2, 3, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33,
        81, 82, 86, 87, 89, 91, 93, 100, 101, 102, 103, 104] = true by decide)
      ⟨0, m, .running⟩ 30 i hi
    change out.mem.regs i = _ at he
    rw [hOut] at he
    exact he
  have aPos : PositionRankReady a L.positions posWidth := by
    constructor
    · rw [aKeep _ (by decide)]; exact hPos.positionsWord
    · rw [aKeep _ (by decide)]; exact hPos.repeatWord
    · rw [aKeep _ (by decide)]; exact hPos.guardWord
    · rw [aKeep _ (by decide)]; exact hPos.fieldWidth
    · rw [aKeep _ (by decide)]; exact hPos.ret
  have aStage : StagedProjectionHeader a L := by
    constructor
    · intro i hi
      have hn : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [aKeep _ (by simp; omega)]; exact hStage.first i hi
    · intro i hi
      have hn : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [aKeep _ (by simp; omega)]; exact hStage.second i hi
    · rw [aKeep _ (by decide)]; exact hStage.mask
  have aFactor : a.regs 45 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L))) := by
    have h0 := aStage.second 0 (by simp [ProjectionLayout.secondWords])
    have hh := L.reorderHead_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [ProjectionLayout.secondWords])] at hh
    simpa only [Nat.add_zero, Option.some.inj hh] using h0
  have aRepair : ProjectionRepairReady a L p width n := by
    constructor
    all_goals simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.putWords, Mem.setReg, Function.update,
      n]
    exact hRet
  rw [hOut]
  refine ⟨rfl, by simp [a, afterPrepareNovelDescriptor, Mem.setReg],
    by simp [a, afterPrepareNovelDescriptor, Mem.setReg], by simp [a, afterPrepareNovelDescriptor, Mem.setReg],
    ⟨aRepair, aPos, (aKeep _ (by decide)).trans hp, aFactor, ?_, ?_, (aKeep _ (by decide)).trans hWidth, ?_, ?_⟩,
    aStage, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update]
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update]
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update, hw.ne']
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update, hw.ne']
  · intro j hj
    have hn : j < 5 := by simpa [fixedMatchWords] using hj
    interval_cases j <;> simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg,
      Mem.putWords, Function.update]
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update]
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update]
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update, hw.ne']
  · simp [a, afterPrepareNovelDescriptor, fixedMatchWords, Mem.setReg, Mem.putWords, Function.update, hw.ne']

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private theorem loadNovelSlotMask_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk loadNovelSlotMask ω ⟨0, m, .running⟩ 2 =
      ⟨1, m.setReg 0 (m.regs 69), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadNovelSlotMask]

private theorem finishNovelPlacement_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys oldCols : List ℕ) (r : ℕ) (hWords : WordBundle m 100 (fixedMatchWords keys oldCols r)) :
    run junk finishNovelPlacement ω ⟨0, m, .running⟩ 8 =
      ⟨7, ((m.setReg 62 (m.regs 1)).setReg 69 (m.regs 0)).putWords 21
        (fixedMatchWords keys oldCols r), .halted⟩ := by
  have h0 := hWords 0 (by simp [fixedMatchWords])
  have h1 := hWords 1 (by simp [fixedMatchWords])
  have h2 := hWords 2 (by simp [fixedMatchWords])
  have h3 := hWords 3 (by simp [fixedMatchWords])
  have h4 := hWords 4 (by simp [fixedMatchWords])
  simp [fixedMatchWords] at h0 h1 h2 h3 h4
  simp [run, Function.iterate_succ_apply', step, finishNovelPlacement, Mem.setReg,
    Function.update, Mem.putWords, fixedMatchWords, h0, h1, h2, h3, h4]

attribute [local irreducible] run

/-- Select a spare slot, clear its bitmap entry and put the saved old
matching fields back in the row editor's input registers. -/
theorem selectNovelSlot_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (keys oldCols : List ℕ) (lo hi : List ℕ) (r capacity mask : ℕ)
    (hCap : capacity ≤ w) (hSlots : SlotAvailability capacity mask (lo ++ hi))
    (hRoom : (lo ++ hi).length < capacity) (hMask : m.regs 69 = .word (BitVec.ofNat w mask))
    (hRows : WordBundle m 100 (fixedMatchWords keys oldCols r)) (hRet : m.regs 68 ≠ .word 0) :
    let out := run junk selectNovelSlot ω ⟨0, m, .running⟩ 20
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      WordBundle out.mem 21 (fixedMatchWords keys oldCols r) ∧
      (∀ j, 10 ≤ j → (j < 21 ∨ 26 ≤ j) → j ≠ 62 → j ≠ 69 → out.mem.regs j = m.regs j) ∧
      ∃ slot next, slot < capacity ∧ slot ∉ lo ++ hi ∧ SlotAvailability capacity next (lo ++ slot :: hi) ∧
        out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧ out.mem.regs 69 = .word (BitVec.ofNat w next) := by
  intro out
  let words := fixedMatchWords keys oldCols r
  have hLen : words.length = 5 := by simp [words, fixedMatchWords]
  let a := run junk loadNovelSlotMask ω ⟨0, m, .running⟩ 2
  have ha : a = ⟨1, m.setReg 0 (m.regs 69), .halted⟩ := loadNovelSlotMask_state junk ω m
  have aMask : a.mem.regs 0 = .word (BitVec.ofNat w mask) := by
    rw [ha]
    simpa [Mem.setReg, Function.update] using hMask
  have aKeep j (hj : 10 ≤ j) : a.mem.regs j = m.regs j := by
    rw [ha]
    simp [Mem.setReg, Function.update_of_ne (show j ≠ 0 by omega)]
  have aRet : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide)).symm ▸ hRet
  let b := run junk takeFusionSlot ω ⟨0, a.mem, .running⟩ 9
  obtain ⟨bH, bHeap, bNext, bCoin, bChoice⟩ :=
    takeFusionSlot_correct junk ω a.mem capacity mask lo hi hCap hSlots aMask
  obtain ⟨slot, next, hSlot, hFresh, _, bSlot, bMask, hNew⟩ :=
    bChoice.resolve_left (fun he => (hSlots.nonzero_of_room hRoom) he.1)
  have bKeep j (hj : 10 ≤ j) : b.mem.regs j = m.regs j :=
    (run_preserves_high junk ω (show writesBelow takeFusionSlot 10 = true by decide)
      ⟨0, a.mem, .running⟩ 9 j hj).trans (aKeep j hj)
  have bRows : WordBundle b.mem 100 words := by
    intro j hj
    rw [bKeep _ (by omega)]
    exact hRows j hj
  have bRet : b.mem.regs 68 ≠ .word 0 := (bKeep 68 (by decide)).symm ▸ hRet
  let c := run junk finishNovelPlacement ω ⟨0, b.mem, .running⟩ 8
  let pre := (b.mem.setReg 62 (b.mem.regs 1)).setReg 69 (b.mem.regs 0)
  have hc : c = ⟨7, pre.putWords 21 words, .halted⟩ :=
    finishNovelPlacement_state junk ω b.mem keys oldCols r bRows
  have trace : FragmentSequenceTrace junk ω 68 selectNovelSlotStages 19 m c.mem :=
    .consChecked (by decide) (by decide) hRet (congrArg Config.status ha)
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet (congrArg Config.status hc) (.nil _)))
  have hout : out = ⟨(linkSequence 68 0 selectNovelSlotStages).length, c.mem, .halted⟩ :=
    trace.halt junk ω 68
  rw [hout]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, slot, next, hSlot, hFresh, hNew, ?_, ?_⟩
  · rw [hc]
    have hFrame : a.mem.heap = m.heap := by rw [ha]; rfl
    exact bHeap.trans hFrame
  · rw [hc]
    have hFrame : a.mem.next = m.next := by rw [ha]; rfl
    exact bNext.trans hFrame
  · rw [hc]
    have hFrame : a.mem.coin = m.coin := by rw [ha]; rfl
    exact bCoin.trans hFrame
  · rw [hc]
    exact Mem.putWords_at pre 21 words
  · intro j hj hOutside h62 h69
    rw [hc, Mem.putWords_outside _ _ _ _ (by simpa only [hLen] using hOutside)]
    simpa [pre, Mem.setReg, Function.update, h62, h69] using bKeep j hj
  · rw [hc, Mem.putWords_outside _ _ _ _ (by right; omega)]
    simpa [pre, Mem.setReg, Function.update] using bSlot
  · rw [hc, Mem.putWords_outside _ _ _ _ (by right; omega)]
    simpa [pre, Mem.setReg, Function.update] using bMask

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def prepWrites : List ℕ :=
  [1, 2, 3, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33,
   81, 82, 86, 87, 89, 91, 93, 100, 101, 102, 103, 104]

private def repairWrites : List ℕ :=
  List.range 20 ++ [40, 45, 47, 48, 49, 50, 56, 70, 71, 72, 74, 75, 76, 77, 78, 79, 90, 92]

private def projectWrites : List ℕ := List.range 21 ++ [26, 28, 30, 80]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
/-- Starting with the result of insertion nomination, compute the new
projection descriptor, reproject the matched key, and pick a spare slot. -/
theorem placeNovelColumn_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (keys lo hi : List ℕ) (query first r s posWidth witness rank cap mask width k : ℕ)
    (hV : L.Valid w) (hFull : L.Complete)
    (h : ExistingPlacementReady m L keys query first r s posWidth witness rank mask)
    (hStage : StagedProjectionHeader m L) (hSel : ProjectionSelectorWords m width (k ^ 2 / 2))
    (hFactorWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth))
    (hp : branchBit query first / L.blockWidth < 2 * L.pairs)
    (hFresh : L.mask.testBit (branchBit query first) = false)
    (hk : 2 ≤ k) (hWidth : width ≤ w) (hFit : width * (k ^ 2 / 2) ≤ w)
    (hOffset : L.bitOffset ≤ width - 1) (hMax : k ^ 2 / 2 ≤ L.maxShift + 1)
    (hCard : (bitSupport (L.mask ||| 2 ^ branchBit query first)).card ≤ k)
    (hPos : 0 < posWidth) (hPosW : posWidth ≤ w) (hPosFit : posWidth * (L.positions.length + 1) ≤ w)
    (hBound : 2 * L.blockWidth * L.pairs < 2 ^ (posWidth - 1))
    (hPosFields : ∀ q ∈ L.positions, q < 2 ^ (posWidth - 1))
    (hNewFit : L.flagsWidth * (L.positions.length + 1) ≤ w)
    (hCount : L.positions.length + 1 ≤ L.flagsWidth)
    (hCap : cap ≤ w) (hSlots : SlotAvailability cap mask (lo ++ hi)) (hRoom : (lo ++ hi).length < cap) :
    let p := branchBit query first
    let col := (L.positions.filter fun q => decide (q < p)).length
    let out := run junk placeNovelColumn ω ⟨0, m, .running⟩ 392
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      (∀ j, j ∈ [32, 38, 39, 57, 59, 60, 61, 64, 68, 85] → out.mem.regs j = m.regs j) ∧
      out.mem.regs 33 ≠ .word 0 ∧
      ∃ shift < k ^ 2 / 2, ∃ slot next,
        let R := (L.reset p shift).addPosition p
        R.Valid w ∧ R.Complete ∧ StagedProjectionHeader out.mem R ∧
        PositionRankReady out.mem R.positions posWidth ∧
        RowRuntimeInputs out.mem keys L.positions R.positions query first r s col witness rank ∧
        slot < cap ∧ slot ∉ lo ++ hi ∧ SlotAvailability cap next (lo ++ slot :: hi) ∧
        out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧ out.mem.regs 69 = .word (BitVec.ofNat w next) := by
  intro p col out
  let a := run junk prepareNovelDescriptor ω ⟨0, m, .running⟩ 30
  obtain ⟨aH, aHeap, aNext, aCoin, aRepair, aStage, aRows, aNew, aOld, aRet93, aRet33⟩ :=
    prepareNovelDescriptor_correct junk ω m L keys r p width k posWidth hV hStage h.rows h.pivot
      hSel h.positions hFactorWidth h.ret
  have aKeep j (hj : j ∉ prepWrites) : a.mem.regs j = m.regs j :=
    run_preserves_outside junk ω (show writesAmong prepareNovelDescriptor prepWrites = true by decide)
      ⟨0, m, .running⟩ 30 j hj
  have aRet68 : a.mem.regs 68 ≠ .word 0 := (aKeep 68 (by decide)).symm ▸ h.positions.ret
  let b := run junk repairNovelProjectionDescriptor ω ⟨0, a.mem, .running⟩ 289
  obtain ⟨bH, bHeap, bNext, bCoin, bRank, shift, hShift, hRV, hRFull, bStage, bPos⟩ :=
    repairNovelProjectionDescriptor_correct junk ω a.mem L p width k posWidth hV hFull hp hFresh hk
      aRepair aStage aRet93 hWidth hFit hOffset hMax hCard hPos hPosW hPosFit hBound hPosFields hNewFit hCount
  let R := (L.reset p shift).addPosition p
  have bKeep j (hj : j ∉ repairWrites) : b.mem.regs j = a.mem.regs j :=
    run_preserves_outside junk ω (show writesAmong repairNovelProjectionDescriptor repairWrites = true by decide)
      ⟨0, a.mem, .running⟩ 289 j hj
  have bRet68 : b.mem.regs 68 ≠ .word 0 := bPos.ret
  have bRet93 : b.mem.regs 93 ≠ .word 0 := (bKeep 93 (by decide)).symm ▸ aRet93
  have bKey : b.mem.regs 37 = .word (BitVec.ofNat w first) :=
    (bKeep 37 (by decide)).trans ((aKeep 37 (by decide)).trans h.firstKey)
  let c := run junk projectRepairedWitness ω ⟨0, b.mem, .running⟩ 52
  obtain ⟨cH, cHeap, cNext, cCoin, cProject⟩ :=
    projectRepairedWitness_correct junk ω b.mem R first hRV bStage bKey bRet93
  have cKeep j (hj : j ∉ projectWrites) : c.mem.regs j = b.mem.regs j :=
    run_preserves_outside junk ω (show writesAmong projectRepairedWitness projectWrites = true by decide)
      ⟨0, b.mem, .running⟩ 52 j hj
  have cRet68 : c.mem.regs 68 ≠ .word 0 := (cKeep 68 (by decide)).symm ▸ bRet68
  have cRows : WordBundle c.mem 100 (fixedMatchWords keys L.positions r) := by
    intro j hj
    rw [cKeep _ (by simp [projectWrites]; omega), bKeep _ (by simp [repairWrites]; omega)]
    exact aRows j hj
  have cMask : c.mem.regs 69 = .word (BitVec.ofNat w mask) :=
    (cKeep 69 (by decide)).trans ((bKeep 69 (by decide)).trans ((aKeep 69 (by decide)).trans h.freeMask))
  let d := run junk selectNovelSlot ω ⟨0, c.mem, .running⟩ 20
  obtain ⟨dH, dHeap, dNext, dCoin, dRows, dKeep, slot, next, hSlot, hNew, hAvail, dSlot, dMask⟩ :=
    selectNovelSlot_correct junk ω c.mem keys L.positions lo hi r cap mask hCap hSlots hRoom cMask cRows cRet68
  have dHeader j (hj : 40 ≤ j) (h62 : j ≠ 62) (h69 : j ≠ 69) (h80 : j ≠ 80) :
      d.mem.regs j = b.mem.regs j := by
    rw [dKeep j (by omega) (by omega) h62 h69]
    exact cKeep j (by simp [projectWrites, h80]; omega)
  have dStage : StagedProjectionHeader d.mem R := by
    constructor
    · intro i hi
      have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [dHeader _ (by omega) (by omega) (by omega) (by omega)]
      exact bStage.first i hi
    · intro i hi
      have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [dHeader _ (by omega) (by omega) (by omega) (by omega)]
      exact bStage.second i hi
    · rw [dHeader 56 (by decide) (by decide) (by decide) (by decide)]
      exact bStage.mask
  have dPos : PositionRankReady d.mem R.positions posWidth := by
    constructor
    · rw [dHeader 70 (by decide) (by decide) (by decide) (by decide)]; exact bPos.positionsWord
    · rw [dHeader 71 (by decide) (by decide) (by decide) (by decide)]; exact bPos.repeatWord
    · rw [dHeader 72 (by decide) (by decide) (by decide) (by decide)]; exact bPos.guardWord
    · rw [dHeader 73 (by decide) (by decide) (by decide) (by decide)]; exact bPos.fieldWidth
    · rw [dHeader 68 (by decide) (by decide) (by decide) (by decide)]; exact bPos.ret
  have dCommon j (hj : j ∈ [32, 38, 39, 57, 59, 60, 61, 64, 68, 85]) : d.mem.regs j = m.regs j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [dKeep _ (by decide) (by decide) (by decide) (by decide), cKeep _ (by decide),
        bKeep _ (by decide), aKeep _ (by decide)]
  have dReady : RowRuntimeInputs d.mem keys L.positions R.positions query first r s col witness rank := by
    refine ⟨dRows, (dCommon 38 (by decide)).trans h.witnessIndex, (dCommon 39 (by decide)).trans h.insertionRank,
      (dCommon 59 (by decide)).trans h.slotWidthWord, ?_, ?_, ?_, ?_, (dCommon 32 (by decide)).symm ▸ h.ret⟩
    · rw [dHeader 77 (by decide) (by decide) (by decide) (by decide)]; exact bRank
    · rw [dKeep 80 (by decide) (by decide) (by decide) (by decide)]; exact cProject
    · rw [dHeader 81 (by decide) (by decide) (by decide) (by decide), bKeep 81 (by decide), aNew]
      exact h.newDirection
    · rw [dHeader 82 (by decide) (by decide) (by decide) (by decide), bKeep 82 (by decide), aOld]
      exact h.oldDirection
  have dRet33 : d.mem.regs 33 ≠ .word 0 := by
    rw [dKeep 33 (by decide) (by decide) (by decide) (by decide), cKeep 33 (by decide), bKeep 33 (by decide)]
    exact aRet33
  have trace : FragmentSequenceTrace junk ω 68 novelPlacementStages 391 m d.mem :=
    .consChecked (by decide) (by decide) h.positions.ret aH
      (.consChecked (by decide) (by decide) aRet68 bH
        (.consChecked (by decide) (by decide) bRet68 cH
          (.consChecked (by decide) (by decide) cRet68 dH (.nil _))))
  have hOut : out = ⟨(linkSequence 68 0 novelPlacementStages).length, d.mem, .halted⟩ :=
    trace.halt junk ω 68
  rw [hOut]
  exact ⟨rfl, dHeap.trans (cHeap.trans (bHeap.trans aHeap)), dNext.trans (cNext.trans (bNext.trans aNext)),
    dCoin.trans (cCoin.trans (bCoin.trans aCoin)), dCommon, dRet33, shift, hShift, slot, next,
    hRV, hRFull, dStage, dPos, dReady, hSlot, hNew, hAvail, dSlot, dMask⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def updatedInsertionHeader {w : ℕ} (m : Mem w) (head : Block w) : Block w :=
  { head with data := Function.update (Function.update (Function.update
    (Function.update (Function.update head.data 20 (m.regs 69)) 21 (m.regs 70))
    22 (m.regs 71)) 23 (m.regs 72)) 24 (m.regs 73) }

private def afterInsertionHeaderStore {w : ℕ} (m : Mem w) (head : Block w) (addr : ℕ) : Mem w :=
  { m.setReg 7 (.word (BitVec.ofNat w 24)) with
    heap := Function.update m.heap addr (some (updatedInsertionHeader m head)) }

set_option maxHeartbeats 1800000 in
private theorem storeInsertionHeader_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 25 ≤ head.size)
    (hown : head.callerOwned = false) (hptr : m.regs 85 = .ptr addr) (hh : m.heap addr = some head) :
    run junk storeInsertionHeader ω ⟨0, m, .running⟩ 11 =
      ⟨10, afterInsertionHeaderStore m head addr, .halted⟩ := by
  have h25 : 25 ≤ 2 ^ w :=
    (show 25 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (i : ℕ) (hi : i < 25) : (BitVec.ofNat w i).toNat = i := by
    simp [Nat.mod_eq_of_lt (hi.trans_le h25)]
  simp [run, Function.iterate_succ_apply', step, storeInsertionHeader,
    afterInsertionHeaderStore, updatedInsertionHeader, hown, hptr, hh,
    -BitVec.toNat_ofNat, hNat 20 (by decide), hNat 21 (by decide), hNat 22 (by decide),
    hNat 23 (by decide), hNat 24 (by decide), show 20 < head.size by omega,
    show 21 < head.size by omega, show 22 < head.size by omega, show 23 < head.size by omega,
    show 24 < head.size by omega, Mem.setReg, Function.update]

attribute [local irreducible] run

/-- Writeback reestablishes the entire heap representation for subsequent
queries and insertions, with the same block sizes and coin cursor. -/
theorem storeInsertionHeader_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr r s posWidth cap mask : ℕ) (hw : 5 ≤ w)
    (hsep : keyAddr ≠ addr) (hptr : m.regs 85 = .ptr addr)
    (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hsize : 25 ≤ head.size) (hown : head.callerOwned = false)
    (hcap : ∃ block, m.heap keyAddr = some block ∧ cap ≤ block.size)
    (hfree : SlotAvailability cap mask slots) (hmask : m.regs 69 = .word (BitVec.ofNat w mask))
    (hpos : PositionRankReady m L.positions posWidth) :
    let out := run junk storeInsertionHeader ω ⟨0, m, .running⟩ 11
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧ ∃ B,
        InsertionHeapNode out.mem addr keyAddr L keys slots r s posWidth cap mask B ∧
        B.size = head.size ∧ (∀ i, 25 ≤ i → B.data i = head.data i) := by
  intro out
  let B := updatedInsertionHeader m head
  let m' := afterInsertionHeaderStore m head addr
  have hOut : out = ⟨10, m', .halted⟩ :=
    storeInsertionHeader_state junk ω m head addr hw hsize hown hptr hnode.header
  have hHeap : m'.heap addr = some B := by simp [m', afterInsertionHeaderStore, B]
  have hOther (j : ℕ) (hj : j ≠ addr) : m'.heap j = m.heap j := by
    simp [m', afterInsertionHeaderStore, hj]
  have hSizes : blockSizes m' = blockSizes m := by
    funext j
    by_cases he : j = addr
    · subst j
      rw [blockSizes, blockSizes, hHeap, hnode.header]
      rfl
    · simp [blockSizes, hOther j he]
  have hSpace : m'.space = m.space := by
    unfold Mem.space
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : j = addr
    · subst j
      rw [hHeap, hnode.header]
      rfl
    · rw [hOther j he]
  have hData (j : ℕ) (hj : j < 20) : B.data j = head.data j := by
    simp [B, updatedInsertionHeader, Function.update, show j ≠ 20 by omega, show j ≠ 21 by omega,
      show j ≠ 22 by omega, show j ≠ 23 by omega, show j ≠ 24 by omega]
  rw [hOut]
  refine ⟨rfl, rfl, rfl, hSpace, hSizes, hOther, B, ⟨?_, ?_, ?_, hfree⟩, rfl, ?_⟩
  · refine ⟨hHeap, hnode.headerSize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [hData _ (by omega)]
      exact hnode.firstWords i hi
    · intro i hi
      have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [hData _ (by omega)]
      exact hnode.secondWords i hi
    · intro i hi
      have h5 : i < 5 := by simpa [fixedMatchWords] using hi
      rw [hData _ (by omega)]
      exact hnode.matchingWords i hi
    · exact (hData _ (by decide)).trans hnode.mask
    · exact (hData _ (by decide)).trans hnode.pointer
    · exact (hData _ (by decide)).trans hnode.slotWord
    · exact (hData _ (by decide)).trans hnode.slotWidth
    · refine ⟨?_, hnode.keyBlock.distinct, hnode.keyBlock.wordFit⟩
      rw [hOther _ hsep]
      exact hnode.keyBlock.contents
  · refine ⟨hsize, hown, ?_, ?_, ?_, ?_, ?_⟩
    · simp [B, updatedInsertionHeader, Function.update, hmask]
    · simp [B, updatedInsertionHeader, Function.update, hpos.positionsWord]
    · simp [B, updatedInsertionHeader, Function.update, hpos.repeatWord]
    · simp [B, updatedInsertionHeader, Function.update, hpos.guardWord]
    · simp [B, updatedInsertionHeader, Function.update, hpos.fieldWidth]
  · rw [hOther _ hsep]
    exact hcap
  · intro i hi
    simp [B, updatedInsertionHeader, Function.update, show i ≠ 20 by omega, show i ≠ 21 by omega,
      show i ≠ 22 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def novelRowRuntimeWrites : List ℕ := [7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 63, 65, 66, 67]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6200000 in
/-- Verify the newly significant column branch starting with a nominated
witness and captured old node. -/
theorem insertNovelTail_trace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head block : Block w) (keys slots : List ℕ)
    (addr keyAddr query r s posWidth cap mask width k : ℕ)
    (i : ℕ) (hi : i < keys.length) (hMatch : Matches keys.toFinset query keys[i])
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hheadSize : 25 ≤ head.size) (hheadOwn : head.callerOwned = false) (hDistinct : keyAddr ≠ addr)
    (hblock : m.heap keyAddr = some block) (hsize : cap ≤ block.size)
    (hCaptured : CapturedInsertHeader m L slots addr keyAddr query s)
    (hInputs : ExistingPlacementReady m L keys query keys[i] r s posWidth i (keyRank keys.toFinset query) mask)
    (hSaved : m.regs 85 = .ptr addr)
    (hquery : query < 2 ^ w) (hfresh : query ∉ keys.toFinset)
    (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·)) (hcover : Covers keys.toFinset L.positions)
    (hNovel : L.mask.testBit (branchBit query keys[i]) = false)
    (hp : branchBit query keys[i] / L.blockWidth < 2 * L.pairs)
    (hCard : (bitSupport (L.mask ||| 2 ^ branchBit query keys[i])).card ≤ k)
    (hSizing : NovelColumnSizing w L r posWidth width k)
    (hSel : ProjectionSelectorWords m width (k ^ 2 / 2))
    (hFactorWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth))
    (hRowFit : r * (keys.length + 1) ≤ w)
    (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hAvail : SlotAvailability cap mask slots) (hRoom : slots.length < cap) (hCap : cap ≤ w)
    (hCapSlot : cap ≤ 2 ^ s) (hret : m.regs 83 ≠ .word 0) :
    let qrank := keyRank keys.toFinset query
    let newKeys := keys.take qrank ++ query :: keys.drop qrank
    ∃ out, FragmentSequenceTrace junk ω 83 insertNovelTailStages 624 m out ∧
      out.next = m.next ∧ out.coin = m.coin ∧ out.space = m.space ∧
      blockSizes out = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.heap j = m.heap j) ∧ newKeys.Pairwise (· < ·) ∧
      ∃ shift < k ^ 2 / 2, ∃ slot next newHead, slot < cap ∧ slot ∉ slots ∧ out.regs 62 = .word (BitVec.ofNat w slot) ∧
        let p := branchBit query keys[i]
        let R := (L.reset p shift).addPosition p
        R.Valid w ∧ R.Complete ∧ Covers newKeys.toFinset R.positions ∧
        InsertionHeapNode out addr keyAddr R newKeys (slots.take qrank ++ slot :: slots.drop qrank)
          r s posWidth cap next newHead ∧
        newHead.size = head.size ∧ (∀ j, 25 ≤ j → newHead.data j = head.data j) := by
  intro qrank newKeys
  let W := BitVec.ofNat w
  let lk := keys.take qrank
  let hk := keys.drop qrank
  let ls := slots.take qrank
  let hs := slots.drop qrank
  have hNo : query ∉ keys := fun hh => hfresh (List.mem_toFinset.mpr hh)
  obtain ⟨hKeySplit, hRank, hNewSort, hNewSet⟩ := sorted_key_insert_at_rank keys query hsort hNo
  have hKeySplit' : lk ++ hk = keys := hKeySplit
  change lk.length = qrank at hRank
  have hSlotSplit : ls ++ hs = slots := List.take_append_drop qrank slots
  have hAlign : ls.length = lk.length := by
    simp only [ls, lk, List.length_take, hnode.keyBlock.length_eq]
  have hN : (lk ++ query :: hk).length = keys.length + 1 := by
    have he := congrArg List.length hKeySplit'
    simp only [List.length_append] at he ⊢
    simp only [List.length_cons]
    omega
  have hS : ∀ i ∈ slots, i < 2 ^ s := fun i hi => (hAvail.liveFits i hi).trans_le hCapSlot
  have hrowWidth : L.positions.length < r := Nat.lt_of_succ_lt hSizing.rowWidth
  have rh : 0 < r := by omega
  have hRold : r * keys.length ≤ w := by rw [Nat.mul_succ] at hRowFit; omega
  let first := keys[i]
  let p := branchBit query first
  let col := (L.positions.filter (fun p' => decide (p' < p))).length
  have mStage : StagedProjectionHeader m L := ⟨hCaptured.first, hCaptured.second, hCaptured.mask⟩
  have hAvail' : SlotAvailability cap mask (ls ++ hs) := by rw [hSlotSplit]; exact hAvail
  have hRoom' : (ls ++ hs).length < cap := by rw [hSlotSplit]; exact hRoom
  let c := run junk placeNovelColumn ω ⟨0, m, .running⟩ 392
  obtain ⟨cH, cHeap, cNext, cCoin, cKeep, c33, shift, hShift, slot, next, hRV, hRFull, cStage, cPos,
      cInputs, cSlotFit, cFresh, cAvail, cSlot, cMask⟩ :=
    placeNovelColumn_correct junk ω m L keys ls hs query first r s posWidth i qrank cap mask width k
      hV hComplete hInputs mStage hSel hFactorWidth hp hNovel hSizing.capacity hSizing.selectorWidth
      hSizing.selectorFit hSizing.selectorOffset hSizing.shiftRange hCard hSizing.positionWidth
      hSizing.positionWord hSizing.positionFit hSizing.positionGuard hSizing.positionBound hSizing.factorFit
      hSizing.factorCount hCap hAvail' hRoom'
  let R := (L.reset p shift).addPosition p
  let earlier := L.positions.takeWhile (fun q => decide (q < p))
  let later := L.positions.dropWhile (fun q => decide (q < p))
  have hPosSplit : earlier ++ later = L.positions := List.takeWhile_append_dropWhile
  have hEarlier : earlier.length = col :=
    congrArg List.length (takeWhile_lt_filter p L.positions (hComplete.sorted.imp (fun he => he.le)))
  have hColumns : R.positions = earlier ++ p :: later := by
    change L.positions.orderedInsert (· ≤ ·) p = _
    rw [List.orderedInsert_eq_take_drop (· ≤ ·) p L.positions]
    simp [earlier, later]
  have hWidth : R.positions.length < r := by
    change (L.positions.orderedInsert (· ≤ ·) p).length < r
    rw [List.orderedInsert_length]
    exact hSizing.rowWidth
  have hcol : col < r := by
    rw [← hEarlier]
    have hh := congrArg List.length hPosSplit
    simp only [List.length_append] at hh
    omega
  let d := run junk prepareRuntimeRowInsert ω ⟨0, c.mem, .running⟩ 21
  obtain ⟨dH, dHeap, dNext, dCoin, dRows, dOffset, dRuntime⟩ :=
    prepareRuntimeRowInsert_correct junk ω c.mem keys L.positions R.positions query first r s col i qrank cInputs
      hne hcol hRold
  have dKeep j (hj : j ∉ novelRowRuntimeWrites) : d.mem.regs j = c.mem.regs j :=
    run_preserves_outside junk ω (show writesAmong prepareRuntimeRowInsert novelRowRuntimeWrites = true by decide)
      ⟨0, c.mem, .running⟩ 21 j hj
  have dStage : StagedProjectionHeader d.mem R := by
    constructor
    · intro j hj
      have hj5 : j < 5 := by simpa [ProjectionLayout.firstWords] using hj
      rw [dKeep (40 + j) (by simp [novelRowRuntimeWrites]; omega)]
      exact cStage.first j hj
    · intro j hj
      have hj6 : j < 6 := by simpa [ProjectionLayout.secondWords] using hj
      rw [dKeep (45 + j) (by simp [novelRowRuntimeWrites]; omega)]
      exact cStage.second j hj
    · rw [dKeep 56 (by decide)]
      exact cStage.mask
  have dCaptured j (hj : j ∈ [32, 57, 59, 60, 61, 64, 68, 85]) : d.mem.regs j = m.regs j := by
    rw [dKeep j (by simp only [novelRowRuntimeWrites, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega),
      cKeep j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; tauto)]
  have dSlot : d.mem.regs 62 = .word (W slot) := (dKeep 62 (by decide)).trans cSlot
  have dMask : d.mem.regs 69 = .word (W next) := (dKeep 69 (by decide)).trans cMask
  have dCount := dRuntime 0 (by simp)
  have dWidth := dRuntime 1 (by simp)
  have dRepeat := dRuntime 2 (by simp)
  simp at dCount dWidth dRepeat
  have hSlotRank : ls.length = qrank := hAlign.trans hRank
  have dPrep : NodeInsertReady d.mem R addr keyAddr query slot r s
      (lk ++ hk).length (s * ls.length) (pack s (ls ++ hs)) := by
    rw [hKeySplit', hSlotSplit, hSlotRank]
    exact ⟨dStage.first, dStage.second, dStage.mask, (dCaptured 57 (by decide)).trans hCaptured.keyPointer,
      (dCaptured 59 (by decide)).trans hCaptured.slotWidth, (dCaptured 60 (by decide)).trans hCaptured.nodePointer,
      (dCaptured 61 (by decide)).trans hCaptured.key, dSlot, dOffset, (dCaptured 64 (by decide)).trans hCaptured.slotsWord,
      dCount, dWidth, dRepeat, (dCaptured 68 (by decide)).symm ▸ hCaptured.outerReturn⟩
  have dMem : d.mem.heap = m.heap := dHeap.trans cHeap
  have dPlan : PreparedNodeInsert d.mem R lk hk ls hs addr keyAddr query slot r s := by
    refine ⟨hword, ⟨head, (congrFun dMem addr).trans hnode.header, hnode.headerSize, hheadOwn⟩,
      hDistinct, ⟨block, (congrFun dMem keyAddr).trans hblock, cSlotFit.trans_le hsize⟩, ?_, hAlign, cFresh,
      hquery, hsw, rh, ?_, ?_, ?_, ?_, cSlotFit.trans_le hCapSlot, dPrep,
      (dCaptured 32 (by decide)).symm ▸ hCaptured.rowReturn⟩
    · rw [hSlotSplit, hKeySplit']
      exact hnode.keyBlock.copy dMem
    · have hLen : (ls ++ slot :: hs).length = slots.length + 1 := by
        have hm := congrArg List.length hSlotSplit
        simp only [List.length_append] at hm
        simp only [List.length_append, List.length_cons]
        omega
      rw [hLen]
      exact hSlotFit
    · rw [hN]; exact hRowFit
    · intro j hj
      exact hS j (hSlotSplit ▸ List.mem_append_left _ hj)
    · intro j hj
      exact hS j (hSlotSplit ▸ List.mem_append_right _ hj)
  have d33 : d.mem.regs 33 ≠ .word 0 := by rw [dKeep 33 (by decide)]; exact c33
  have hSplit : i < (lk ++ hk).length := by rw [hKeySplit']; exact hi
  have hKey : (lk ++ hk)[i] = first := by simp [hKeySplit', first]
  let e := run junk insertPreparedNodeNewColumn ω ⟨0, d.mem, .running⟩ 200
  obtain ⟨eH, eNext, eCoin, eSpace, eSizes, eOther, eSelected, B, old, eNode, eOld, eFrame⟩ :=
    insertPreparedNodeNewColumn_correct junk ω d.mem R lk hk ls hs earlier later addr keyAddr query slot r s
      first i dPlan (by rw [hKeySplit']; exact hMatch) (by rw [hKeySplit']; exact hfresh) hSplit hKey
      (by rw [hKeySplit', hPosSplit]; exact hcover) hColumns (by rw [hPosSplit]; exact hComplete.fresh hNovel)
      hRFull.sorted hWidth (by rw [hKeySplit', hPosSplit, hEarlier, hRank]; exact dRows) d33
  have hOld : old = head := Option.some.inj (eOld.symm.trans ((congrFun dMem addr).trans hnode.header))
  subst old
  have eKeep j (hj : 68 ≤ j) : e.mem.regs j = d.mem.regs j :=
    run_preserves_high junk ω (show writesBelow insertPreparedNodeNewColumn 68 = true by decide)
      ⟨0, d.mem, .running⟩ 200 j hj
  have ePos : PositionRankReady e.mem R.positions posWidth := by
    constructor
    · rw [eKeep 70 (by decide), dKeep 70 (by decide)]; exact cPos.positionsWord
    · rw [eKeep 71 (by decide), dKeep 71 (by decide)]; exact cPos.repeatWord
    · rw [eKeep 72 (by decide), dKeep 72 (by decide)]; exact cPos.guardWord
    · rw [eKeep 73 (by decide), dKeep 73 (by decide)]; exact cPos.fieldWidth
    · rw [eKeep 68 (by decide), dKeep 68 (by decide)]; exact cPos.ret
  have eMask : e.mem.regs 69 = .word (W next) := (eKeep 69 (by decide)).trans dMask
  have eSave : e.mem.regs 85 = .ptr addr := by
    rw [eKeep 85 (by decide), dCaptured 85 (by decide)]
    exact hSaved
  have eCap : ∃ O, e.mem.heap keyAddr = some O ∧ cap ≤ O.size := by
    obtain ⟨O, hO, _, _⟩ := eNode.keyBlock.contents
    have he := congrFun (eSizes.trans (blockSizes_congr dMem)) keyAddr
    have hEq : O.size = block.size := by simpa [blockSizes, hO, hblock] using he
    exact ⟨O, hO, hsize.trans_eq hEq.symm⟩
  let f := run junk storeInsertionHeader ω ⟨0, e.mem, .running⟩ 11
  obtain ⟨fH, fNext, fCoin, fSpace, fSizes, fOther, F, fNode, fSize, fTail⟩ :=
    storeInsertionHeader_correct junk ω e.mem R B newKeys (ls ++ slot :: hs) addr keyAddr r s posWidth cap next
      hword hDistinct eSave eNode (eFrame.size.symm ▸ hheadSize) (eFrame.owner.trans hheadOwn) eCap cAvail eMask ePos
  have fSelected : f.mem.regs 62 = .word (BitVec.ofNat w slot) :=
    (run_preserves_outside junk ω (show writesAmong storeInsertionHeader [7] = true by decide)
      ⟨0, e.mem, .running⟩ 11 62 (by decide)).trans eSelected
  have cReturn : c.mem.regs 83 ≠ .word 0 := by
    rw [run_private_register junk ω (show PrivateRegister placeNovelColumn 83 from
      (checkLinkedFragment_sound (show checkLinkedFragment placeNovelColumn 83 = true by decide)).2)
      ⟨0, m, .running⟩ 392]
    exact hret
  have dReturn : d.mem.regs 83 ≠ .word 0 := by rw [dKeep 83 (by decide)]; exact cReturn
  have eReturn : e.mem.regs 83 ≠ .word 0 := by rw [eKeep 83 (by decide)]; exact dReturn
  have trace : FragmentSequenceTrace junk ω 83 insertNovelTailStages 624 m f.mem :=
    .consChecked (by decide) (by decide) hret cH
      (.consChecked (by decide) (by decide) cReturn dH
        (.consChecked (by decide) (by decide) dReturn eH
          (.consChecked (by decide) (by decide) eReturn fH (.nil _))))
  have dN : d.mem.next = m.next := dNext.trans cNext
  have dC : d.mem.coin = m.coin := dCoin.trans cCoin
  have dSpace : d.mem.space = m.space := by unfold Mem.space; rw [dN, dMem]
  have hCover : Covers newKeys.toFinset R.positions := by
    rw [show newKeys.toFinset = insert query keys.toFinset from hNewSet]
    apply covers_after_key_insert hMatch hfresh
    · intro x hx q hCare
      exact (List.mem_orderedInsert (· ≤ ·)).mpr (Or.inr (hcover x hx q hCare))
    · exact (List.mem_orderedInsert (· ≤ ·)).mpr (Or.inl rfl)
  exact ⟨f.mem, trace, fNext.trans (eNext.trans dN), fCoin.trans (eCoin.trans dC),
    fSpace.trans (eSpace.trans dSpace), fSizes.trans (eSizes.trans (blockSizes_congr dMem)),
    (fun j ha hk => (fOther j ha).trans ((eOther j ha hk).trans (congrFun dMem j))), hNewSort,
    shift, hShift, slot, next, F, cSlotFit, fun hm => cFresh (hSlotSplit.symm ▸ hm), fSelected,
    hRV, hRFull, hCover, fNode, fSize.trans eFrame.size, fun j hj => (fTail j hj).trans (eFrame.data j (by omega))⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem ProjectionSelectorHeader.copy {w : ℕ} {head B : Block w} {flagsWidth width count : ℕ}
    (h : ProjectionSelectorHeader head flagsWidth width count) (hsize : B.size = head.size)
    (hdata : ∀ i, 25 ≤ i → B.data i = head.data i) : ProjectionSelectorHeader B flagsWidth width count :=
  ⟨hsize.symm ▸ h.size, (hdata 25 (by decide)).trans h.flags, (hdata 26 (by decide)).trans h.widthWord,
    (hdata 27 (by decide)).trans h.repeatWord, (hdata 28 (by decide)).trans h.guardWord,
    (hdata 29 (by decide)).trans h.weights⟩

private def loadedProjectionSelectors {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := (m.setReg 7 (.word (BitVec.ofNat w 25))).setReg 88 (head.data 25)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 26))).setReg 95 (head.data 26)
  let c := (b.setReg 7 (.word (BitVec.ofNat w 27))).setReg 96 (head.data 27)
  let d := (c.setReg 7 (.word (BitVec.ofNat w 28))).setReg 97 (head.data 28)
  (d.setReg 7 (.word (BitVec.ofNat w 29))).setReg 98 (head.data 29)

private theorem loadProjectionSelectors_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr : ℕ) (hw : 5 ≤ w) (hsize : 30 ≤ head.size)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr) :
    run junk loadProjectionSelectors ω ⟨0, m, .running⟩ 11 =
      ⟨10, loadedProjectionSelectors m head, .halted⟩ := by
  have h30 : 30 ≤ 2 ^ w :=
    (show 30 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (i : ℕ) (hi : i < 30) : (BitVec.ofNat w i).toNat = i := by
    simp [Nat.mod_eq_of_lt (hi.trans_le h30)]
  simp [run, Function.iterate_succ_apply', step, loadProjectionSelectors, loadedProjectionSelectors,
    Mem.setReg, Function.update, hptr, hh, -BitVec.toNat_ofNat,
    hNat 25 (by decide), hNat 26 (by decide), hNat 27 (by decide), hNat 28 (by decide), hNat 29 (by decide),
    show 25 < head.size by omega, show 26 < head.size by omega, show 27 < head.size by omega,
    show 28 < head.size by omega, show 29 < head.size by omega]

attribute [local irreducible] run

/-- Load every projection selector into its operational register from
the node pointer, preserving the ordinary and auxiliary inputs. -/
theorem loadProjectionSelectors_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (head : Block w) (addr flagsWidth width count : ℕ) (hw : 5 ≤ w)
    (hh : m.heap addr = some head) (hptr : m.regs 8 = .ptr addr)
    (h : ProjectionSelectorHeader head flagsWidth width count) :
    let out := run junk loadProjectionSelectors ω ⟨0, m, .running⟩ 11
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 88 = .word (BitVec.ofNat w flagsWidth) ∧ ProjectionSelectorWords out.mem width count ∧
      (∀ i, 8 ≤ i → i ≤ 85 → out.mem.regs i = m.regs i) := by
  intro out
  have hOut : out = ⟨10, loadedProjectionSelectors m head, .halted⟩ :=
    loadProjectionSelectors_state junk ω m head addr hw h.size hh hptr
  rw [hOut]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.flags]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.widthWord]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.repeatWord]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.guardWord]
  · simp [loadedProjectionSelectors, Mem.setReg, Function.update, h.weights]
  · intro i hlo hhi
    simp [loadedProjectionSelectors, Mem.setReg, Function.update, show i ≠ 7 by omega, show i ≠ 88 by omega,
      show i ≠ 95 by omega, show i ≠ 96 by omega, show i ≠ 97 by omega, show i ≠ 98 by omega]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement

/-- Dispatch itself costs one step and leaves the memory untouched.
The selected closed fragment has its original trace at the new address. -/
theorem run_dispatchFragments {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre zero nonzero post : Program) (flag t : ℕ) (m : Mem w)
    (hz : ClosedFragment zero) (hn : ClosedFragment nonzero)
    (hlenz : 0 < zero.length) (hlenn : 0 < nonzero.length) :
    let code := pre ++ dispatchFragments pre.length flag zero nonzero ++ post
    let out := run junk code ω ⟨pre.length, m, .running⟩ (1 + t)
    let isZero := m.regs flag = .word 0
    let chosen := if isZero then zero else nonzero
    let addr := pre.length + 1 + (if isZero then 0 else zero.length)
    out = offsetConfig addr (run junk chosen ω ⟨0, m, .running⟩ t) := by
  intro code out isZero chosen addr
  let begin := pre.length + 1
  let jump := begin + zero.length
  let branch : Program := [.bnz flag jump]
  let left := zero.map (Instr.relocated begin)
  let right := nonzero.map (Instr.relocated jump)
  have hcode : code = ((pre ++ branch) ++ left) ++ right ++ post := by
    simp [code, dispatchFragments, begin, jump, branch, left, right, List.append_assoc]
  have hInstr : code[pre.length]? = some (.bnz flag jump) := by
    change (pre ++ dispatchFragments pre.length flag zero nonzero ++ post)[pre.length]? = _
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hStep : run junk code ω ⟨pre.length, m, .running⟩ 1 =
      ⟨if isZero then begin else jump, m, .running⟩ := by
    simp [run, step, hInstr, isZero, begin]
    split <;> rfl
  change run junk code ω ⟨pre.length, m, .running⟩ (1 + t) = _
  rw [run_add_steps, hStep]
  have hBegin : (pre ++ branch).length = begin := by simp [begin, branch]
  have hJump : ((pre ++ branch) ++ left).length = jump := by
    rw [List.length_append, hBegin]
    simp [jump, left]
  by_cases he : isZero
  · have ht := run_closed_relocated junk ω (pre ++ branch) zero (right ++ post)
      ⟨0, m, .running⟩ t hz hlenz
    rw [hcode]
    simpa only [hBegin, left, offsetConfig, Nat.add_zero, if_pos he, chosen, addr, begin, List.append_assoc]
      using ht
  · have ht := run_closed_relocated junk ω ((pre ++ branch) ++ left) nonzero post
      ⟨0, m, .running⟩ t hn hlenn
    rw [hJump] at ht
    rw [hcode]
    simpa only [right, offsetConfig, Nat.add_zero, if_neg he, chosen, addr, jump, begin, List.append_assoc]
      using ht

/-- Attach a conditional continuation to a verified prefix. Both
branches may be checked against the actual state returned by the prefix. -/
theorem FragmentSequenceTrace.dispatchHalt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (ret flag : ℕ) {codes : List Program} {T : ℕ} {m mid : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m mid)
    (pre zero nonzero post : Program) (t : ℕ)
    (hz : ClosedFragment zero) (hn : ClosedFragment nonzero)
    (hlenz : 0 < zero.length) (hlenn : 0 < nonzero.length)
    (hHalt : (run junk (if mid.regs flag = .word 0 then zero else nonzero)
      ω ⟨0, mid, .running⟩ t).status = .halted) :
    let front := pre ++ linkSequence ret pre.length codes
    let code := front ++ dispatchFragments front.length flag zero nonzero ++ post
    let isZero := mid.regs flag = .word 0
    let addr := front.length + 1 + (if isZero then 0 else zero.length)
    run junk code ω ⟨pre.length, m, .running⟩ (T + (1 + t)) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) := by
  intro front code isZero addr
  let switched := dispatchFragments front.length flag zero nonzero
  obtain ⟨s, hs, hsRun⟩ := trace.link junk ω ret pre (switched ++ post)
  have hRun : run junk code ω ⟨pre.length, m, .running⟩ s = ⟨front.length, mid, .running⟩ := by
    simpa only [code, front, switched, List.append_assoc, List.length_append] using hsRun
  have hNext : run junk code ω ⟨front.length, mid, .running⟩ (1 + t) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) :=
    run_dispatchFragments junk ω front zero nonzero post flag t mid hz hn hlenz hlenn
  have hAt : run junk code ω ⟨pre.length, m, .running⟩ (s + (1 + t)) =
      offsetConfig addr (run junk (if isZero then zero else nonzero) ω ⟨0, mid, .running⟩ t) := by
    rw [run_add_steps, hRun]
    exact hNext
  have hStop : (offsetConfig addr (run junk (if isZero then zero else nonzero)
      ω ⟨0, mid, .running⟩ t)).status ≠ .running := by
    change (run junk (if mid.regs flag = .word 0 then zero else nonzero)
      ω ⟨0, mid, .running⟩ t).status ≠ .running
    rw [hHalt]
    decide
  rw [show T + (1 + t) = (s + (1 + t)) + (T - s) by omega, run_add_steps, hAt,
    run_stable _ _ _ _ hStop]

end DynStrings.Supplement

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem sequence_preservesRegister {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret : ℕ} {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) (r : ℕ)
    (h : ∀ code ∈ codes, PrivateRegister code r) : out.regs r = m.regs r := by
  induction trace with
  | nil => rfl
  | @cons code rest m out t T hlen hclosed hpriv hret hhalt tail ih =>
    exact (ih (fun code hc => h code (List.mem_cons_of_mem _ hc))).trans
      (run_private_register junk ω (h code List.mem_cons_self) ⟨0, m, .running⟩ t)

attribute [local irreducible] run

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6200000 in
/-- After loading the heap fields, nominate once and dispatch on the
actual significance test. Both branches finish with a node that can
serve subsequent lookup, rank and insertion operations. -/
theorem insertLoadedFusionNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr query r s posWidth cap mask width k : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hDistinct : keyAddr ≠ addr) (hready : SlottedLookupReady m L keys slots keyAddr r s query)
    (hptr : m.regs 8 = .ptr addr) (hSaved : m.regs 85 = .ptr addr)
    (hquery : query < 2 ^ w) (hfresh : query ∉ keys.toFinset)
    (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·)) (hcover : Covers keys.toFinset L.positions)
    (hGap : ∀ first, Matches keys.toFinset query first →
      let p := branchBit query first
      L.mask.testBit p = false → p / L.blockWidth < 2 * L.pairs ∧ (bitSupport (L.mask ||| 2 ^ p)).card ≤ k)
    (hSizing : NovelColumnSizing w L r posWidth width k)
    (hSel : ProjectionSelectorWords m width (k ^ 2 / 2))
    (hFactorWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth))
    (hRowFit : r * (keys.length + 1) ≤ w) (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hPos : PositionRankReady (m.setReg 68 (.word 1)) L.positions posWidth)
    (hRoom : slots.length < cap) (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s)
    (hMask : m.regs 69 = .word (BitVec.ofNat w mask)) (hret : m.regs 83 ≠ .word 0) :
    let rank := keyRank keys.toFinset query
    let newKeys := keys.take rank ++ query :: keys.drop rank
    let out := run junk insertLoadedFusionNode ω ⟨0, m, .running⟩ 874
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧ newKeys.Pairwise (· < ·) ∧
      ∃ R slot next B, R.Valid w ∧ R.Complete ∧ Covers newKeys.toFinset R.positions ∧ slot < cap ∧ slot ∉ slots ∧ out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
        InsertionHeapNode out.mem addr keyAddr R newKeys (slots.take rank ++ slot :: slots.drop rank)
          r s posWidth cap next B ∧ R.flagsWidth = L.flagsWidth ∧
        B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) ∧
        (R = L ∨ ∃ first, Matches keys.toFinset query first ∧
          L.mask.testBit (branchBit query first) = false ∧ ∃ shift < k ^ 2 / 2,
            R = (L.reset (branchBit query first) shift).addPosition (branchBit query first)) := by
  intro rank newKeys out
  have hrowWidth : L.positions.length < r := Nat.lt_of_succ_lt hSizing.rowWidth
  have hrw : r ≤ w := by rw [Nat.mul_succ] at hRowFit; omega
  have hRold : r * keys.length ≤ w := by rw [Nat.mul_succ] at hRowFit; omega
  have hSold : s * slots.length ≤ w := by rw [Nat.mul_succ] at hSlotFit; omega
  have hSlotWord : ∀ i ∈ slots, i < 2 ^ s := fun i hi => (hnode.free.liveFits i hi).trans_le hCapSlot
  obtain ⟨b, bTrace, bHeap, bNext, bCoin, bKeep, bCap, i, hi, hMatch, bInputs, bFlag⟩ :=
    loadedInsertNomination_trace junk ω m L keys slots addr keyAddr query r s posWidth mask
      (by omega) hV hready hptr hquery hne hsort hcover hrowWidth hrw hRold hsw hSold hSlotWord hPos hMask hret
  have bSpace : b.space = m.space := by unfold Mem.space; rw [bNext, bHeap]
  have bNode : SlottedHeapNode b addr keyAddr L keys slots r s head :=
    ⟨(congrFun bHeap addr).trans hnode.node.header, hnode.node.headerSize, hnode.node.firstWords,
      hnode.node.secondWords, hnode.node.matchingWords, hnode.node.mask, hnode.node.pointer, hnode.node.slotWord,
      hnode.node.slotWidth, hnode.node.keyBlock.copy bHeap⟩
  obtain ⟨block, hblock, hsize⟩ := hnode.keyCapacity
  have bBlock : b.heap keyAddr = some block := (congrFun bHeap keyAddr).trans hblock
  have bRet : b.regs 83 ≠ .word 0 := (bKeep 83 (by decide)).symm ▸ hret
  have bSave : b.regs 85 = .ptr addr := (bKeep 85 (by decide)).trans hSaved
  have hz : ClosedFragment insertNovelTail :=
    (checkLinkedFragment_sound (show checkLinkedFragment insertNovelTail 83 = true by decide)).1
  have hn : ClosedFragment commitExistingTail :=
    (checkLinkedFragment_sound (show checkLinkedFragment commitExistingTail 83 = true by decide)).1
  let selected := if b.regs 7 = .word 0 then insertNovelTail else commitExistingTail
  let final := run junk selected ω ⟨0, b, .running⟩ 625
  have hFinal :
      final.status = .halted ∧ final.mem.next = m.next ∧ final.mem.coin = m.coin ∧ final.mem.space = m.space ∧
      blockSizes final.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → final.mem.heap j = m.heap j) ∧ newKeys.Pairwise (· < ·) ∧
      ∃ R slot next B, R.Valid w ∧ R.Complete ∧ Covers newKeys.toFinset R.positions ∧ slot < cap ∧ slot ∉ slots ∧ final.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
        InsertionHeapNode final.mem addr keyAddr R newKeys (slots.take rank ++ slot :: slots.drop rank)
          r s posWidth cap next B ∧ R.flagsWidth = L.flagsWidth ∧
        B.size = head.size ∧ (∀ j, 25 ≤ j → B.data j = head.data j) ∧
        (R = L ∨ ∃ first, Matches keys.toFinset query first ∧
          L.mask.testBit (branchBit query first) = false ∧ ∃ shift < k ^ 2 / 2,
            R = (L.reset (branchBit query first) shift).addPosition (branchBit query first)) := by
    cases hPresent : L.mask.testBit (branchBit query keys[i]) with
    | false =>
      have hFlag : b.regs 7 = .word 0 := by
        change b.regs 7 = .word (0#w)
        simpa only [hPresent, Bool.false_eq_true, if_false] using bFlag
      have bSel : ProjectionSelectorWords b width (k ^ 2 / 2) :=
        ⟨(bKeep 95 (by decide)).trans hSel.widthWord, (bKeep 96 (by decide)).trans hSel.repeatWord,
          (bKeep 97 (by decide)).trans hSel.guardWord, (bKeep 98 (by decide)).trans hSel.weights⟩
      obtain ⟨hp, hCard⟩ := hGap keys[i] hMatch hPresent
      obtain ⟨f, fTrace, fNext, fCoin, fSpace, fSizes, fOther, hSort, shift, hShift, slot, next, B, hSlot, hFree, fSelected,
          hRV, hRFull, hCover, fNode, fSize, fData⟩ :=
        insertNovelTail_trace junk ω b L head block keys slots addr keyAddr query r s posWidth cap mask width k
          i hi hMatch hword hV hComplete bNode hnode.aux.size hnode.aux.owned hDistinct bBlock hsize bCap bInputs
          bSave hquery hfresh hne hsort hcover hPresent hp hCard hSizing bSel
          ((bKeep 88 (by decide)).trans hFactorWidth) hRowFit hSlotFit hsw hnode.free hRoom hCap hCapSlot bRet
      have hRun : final = ⟨(linkSequence 83 0 insertNovelTailStages).length, f, .halted⟩ := by
        simpa only [final, selected, if_pos hFlag, insertNovelTail] using fTrace.halt junk ω 83
      rw [hRun]
      exact ⟨rfl, fNext.trans bNext, fCoin.trans bCoin, fSpace.trans bSpace,
        fSizes.trans (blockSizes_congr bHeap),
        (fun j ha hk => (fOther j ha hk).trans (congrFun bHeap j)), hSort, (L.reset (branchBit query keys[i]) shift).addPosition
          (branchBit query keys[i]), slot, next, B, hRV, hRFull, hCover, hSlot, hFree, fSelected, fNode, rfl, fSize, fData, Or.inr ⟨keys[i], hMatch, hPresent, shift, hShift, rfl⟩⟩
    | true =>
      have hFlagWord : b.regs 7 = .word (1 : BitVec w) := by simpa [hPresent] using bFlag
      have hFlag : b.regs 7 ≠ .word 0 := by rw [hFlagWord]; simp [show w ≠ 0 by omega]
      have hPosFit : posWidth * L.positions.length ≤ w := by
        have he := hSizing.positionFit
        rw [Nat.mul_succ] at he
        omega
      obtain ⟨e, eTrace, eNext, eCoin, eSpace, eSizes, eOther, slot, next, E, hSlot, hFree, eSelected, eMask, eAvail, eNode, eFrame⟩ :=
        insertExistingTail_trace junk ω b L head block keys slots addr keyAddr query r s posWidth cap mask i hi hMatch
          hword hV hComplete bNode hnode.aux.owned hDistinct bBlock hsize bCap bInputs hquery hfresh hne hsort hcover
          hPresent hrowWidth hRowFit hSlotFit hsw hSizing.positionWidth hSizing.positionWord hPosFit hSizing.positionBound
          hnode.free hRoom hCap hCapSlot bRet
      have eKeep (j : ℕ) (hj : 83 ≤ j) : e.regs j = b.regs j := by
        apply sequence_preservesRegister eTrace
        intro code hc
        have hAll : insertExistingTailStages.all (fun code => writesBelow code 83) = true := by decide
        exact writesBelow_private (List.all_eq_true.mp hAll code hc) hj
      have eSave : e.regs 85 = .ptr addr := (eKeep 85 (by decide)).trans bSave
      have eRet : e.regs 83 ≠ .word 0 := (eKeep 83 (by decide)).symm ▸ bRet
      have eCap : ∃ O, e.heap keyAddr = some O ∧ cap ≤ O.size := by
        obtain ⟨O, hO, _, _⟩ := eNode.keyBlock.contents
        have he := congrFun eSizes keyAddr
        have hEq : O.size = block.size := by simpa [blockSizes, hO, bBlock] using he
        exact ⟨O, hO, hsize.trans_eq hEq.symm⟩
      let f := run junk storeInsertionFreeMask ω ⟨0, e, .running⟩ 3
      obtain ⟨fH, fNext, fCoin, fSpace, fSizes, fOther, B, fNode, fSize, fData⟩ :=
        storeInsertionFreeMask_correct junk ω e L head E newKeys (slots.take rank ++ slot :: slots.drop rank)
          addr keyAddr r s posWidth cap mask next hword hDistinct eSave eNode hnode.aux eFrame eCap eAvail eMask
      have fSelected : f.mem.regs 62 = .word (BitVec.ofNat w slot) :=
        (run_preserves_outside junk ω (show writesAmong storeInsertionFreeMask [7] = true by decide)
          ⟨0, e, .running⟩ 3 62 (by decide)).trans eSelected
      have fTrace : FragmentSequenceTrace junk ω 83 commitExistingTailStages 278 b f.mem :=
        eTrace.append (.consChecked (by decide) (by decide) eRet fH (.nil _))
      have hf : run junk commitExistingTail ω ⟨0, b, .running⟩ 279 =
          ⟨(linkSequence 83 0 commitExistingTailStages).length, f.mem, .halted⟩ := fTrace.halt junk ω 83
      have hRun : final = ⟨(linkSequence 83 0 commitExistingTailStages).length, f.mem, .halted⟩ := by
        change run junk (if b.regs 7 = .word 0 then insertNovelTail else commitExistingTail) ω
          ⟨0, b, .running⟩ 625 = _
        rw [if_neg hFlag, show 625 = 279 + 346 by decide, run_add_steps, hf,
          run_stable _ _ _ _ (by change Status.halted ≠ Status.running; decide)]
      obtain ⟨_, _, hSort, hSet⟩ := sorted_key_insert_at_rank keys query hsort (fun h => hfresh (List.mem_toFinset.mpr h))
      have hCover : Covers newKeys.toFinset L.positions := by
        change Covers ((keys.take rank ++ query :: keys.drop rank).toFinset) L.positions
        rw [hSet]
        exact covers_after_key_insert hMatch hfresh hcover ((hComplete.bits _).mpr hPresent)
      rw [hRun]
      exact ⟨rfl, fNext.trans (eNext.trans bNext), fCoin.trans (eCoin.trans bCoin), fSpace.trans (eSpace.trans bSpace),
        fSizes.trans (eSizes.trans (blockSizes_congr bHeap)),
        (fun j ha hk => (fOther j ha).trans ((eOther j ha hk).trans (congrFun bHeap j))), hSort, L, slot, next, B,
        hV, hComplete, hCover, hSlot, hFree, fSelected, fNode, rfl, fSize, fData, Or.inl rfl⟩
  have hRun : out =
      offsetConfig ((linkSequence 83 0 loadedInsertNominationStages).length + 1 +
        (if b.regs 7 = .word 0 then 0 else insertNovelTail.length)) final := by
    change run junk insertLoadedFusionNode ω ⟨0, m, .running⟩ (248 + (1 + 625)) = _
    simpa only [insertLoadedFusionNode, List.length_nil, List.nil_append, List.append_nil, final, selected] using
      bTrace.dispatchHalt junk ω 83 7 [] insertNovelTail commitExistingTail [] 625
        hz hn (by decide) (by decide) hFinal.1
  rw [hRun]
  exact hFinal

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
/-- Read a nonempty fusion node through its pointer and insert a fresh
key with one runtime test selecting the significant-column case. -/
theorem insertHeapFusionNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr x r s posWidth cap mask width k : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hSelectors : ProjectionSelectorHeader head L.flagsWidth width (k ^ 2 / 2))
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hfresh : x ∉ keys.toFinset) (hne : keys ≠ []) (hsort : keys.Pairwise (· < ·))
    (hcover : Covers keys.toFinset L.positions)
    (hGap : ∀ first, Matches keys.toFinset x first →
      let p := branchBit x first
      L.mask.testBit p = false → p / L.blockWidth < 2 * L.pairs ∧ (bitSupport (L.mask ||| 2 ^ p)).card ≤ k)
    (hSizing : NovelColumnSizing w L r posWidth width k)
    (hRowFit : r * (keys.length + 1) ≤ w) (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hRoom : slots.length < cap) (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) :
    let rank := keyRank keys.toFinset x
    let newKeys := keys.take rank ++ x :: keys.drop rank
    let out := run junk insertHeapFusionNode ω ⟨0, m, .running⟩ 963
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧ newKeys.Pairwise (· < ·) ∧
      ∃ R slot next B, R.Valid w ∧ R.Complete ∧ Covers newKeys.toFinset R.positions ∧ slot < cap ∧ slot ∉ slots ∧ out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
        InsertionHeapNode out.mem addr keyAddr R newKeys (slots.take rank ++ slot :: slots.drop rank)
          r s posWidth cap next B ∧ ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) ∧
        (R = L ∨ ∃ first, Matches keys.toFinset x first ∧ L.mask.testBit (branchBit x first) = false ∧
          ∃ shift < k ^ 2 / 2, R = (L.reset (branchBit x first) shift).addPosition (branchBit x first)) := by
  intro rank newKeys out
  let init := (m.setReg 85 (m.regs 8)).setReg 84 (.word 1)
  let start := init.setReg 32 (.word 1)
  have initKeep : init.regs 8 = .ptr addr := by simpa [init, Mem.setReg, Function.update] using hptr
  have initQuery : init.regs 28 = .word (BitVec.ofNat w x) := by
    simpa [init, Mem.setReg, Function.update] using hinput
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    have hw : 0 < w := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] at h
    exact Nat.one_ne_zero h
  have startRet : start.regs 84 ≠ .word 0 := by
    simpa only [start, init, Mem.setReg, Function.update_of_ne (by decide : (84 : ℕ) ≠ 32),
      Function.update_self] using hOne
  obtain ⟨a, atr, aQuery, _, aHeap, aNext, aCoin, aKeep⟩ := loadSlottedNode_trace junk ω init L keys slots
    addr keyAddr r s x head hword (hnode.node.copy rfl) initKeep initQuery
  have atr84 : FragmentSequenceTrace junk ω 84 loadSlottedNodeStages 62 start a := by
    apply atr.retarget _ startRet
    intro code hc
    have each : loadSlottedNodeStages.all (fun code => writesBelow code 84) = true := by decide
    exact writesBelow_private (List.all_eq_true.mp each code hc) (by decide)
  have aPtr : a.regs 8 = .ptr addr := (aKeep _ (Or.inl rfl)).trans initKeep
  have aRet : a.regs 84 ≠ .word 0 := by rw [aKeep _ (Or.inr (by decide))]; exact hOne
  have aSave : a.regs 85 = .ptr addr := by
    rw [aKeep _ (Or.inr (by decide))]
    simpa [init, Mem.setReg, Function.update] using hptr
  let b := run junk loadInsertionHeader ω ⟨0, a, .running⟩ 12
  obtain ⟨bH, bHeap, bNext, bCoin, bMask, bPos, b83, bKeep⟩ :=
    loadInsertionHeader_correct junk ω a head L.positions addr posWidth mask hword
      ((congrFun aHeap addr).trans hnode.node.header) aPtr hnode.aux
  have bPtr : b.mem.regs 8 = .ptr addr := (bKeep _ (Or.inl rfl)).trans aPtr
  have bQuery := aQuery.copyRange bHeap (fun i hl hh => bKeep i (Or.inr (Or.inl ⟨hl, hh⟩)))
  have bMem : b.mem.heap = m.heap := bHeap.trans aHeap
  have bRet : b.mem.regs 84 ≠ .word 0 := by rw [bKeep _ (Or.inr (Or.inr (by decide)))]; exact aRet
  have bSave : b.mem.regs 85 = .ptr addr := (bKeep _ (Or.inr (Or.inr (by decide)))).trans aSave
  let c := run junk loadProjectionSelectors ω ⟨0, b.mem, .running⟩ 11
  obtain ⟨cH, cHeap, cNext, cCoin, cWidth, cSelectors, cKeep⟩ :=
    loadProjectionSelectors_correct junk ω b.mem head addr L.flagsWidth width (k ^ 2 / 2) hword
      ((congrFun bMem addr).trans hnode.node.header) bPtr hSelectors
  have cPtr : c.mem.regs 8 = .ptr addr := (cKeep 8 (by decide) (by decide)).trans bPtr
  have cSave : c.mem.regs 85 = .ptr addr := (cKeep 85 (by decide) (by decide)).trans bSave
  have cRet : c.mem.regs 84 ≠ .word 0 := by rw [cKeep 84 (by decide) (by decide)]; exact bRet
  have c83 : c.mem.regs 83 ≠ .word 0 := by rw [cKeep 83 (by decide) (by decide)]; exact b83
  have cQuery := bQuery.copyRange cHeap (fun i hlo hhi => cKeep i (by omega) (by omega))
  have cMem : c.mem.heap = m.heap := cHeap.trans bMem
  have cPos : PositionRankReady (c.mem.setReg 68 (.word 1)) L.positions posWidth := by
    constructor
    · change c.mem.regs 70 = _
      exact (cKeep 70 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (70 : ℕ) ≠ 68)] using bPos.positionsWord)
    · change c.mem.regs 71 = _
      exact (cKeep 71 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (71 : ℕ) ≠ 68)] using bPos.repeatWord)
    · change c.mem.regs 72 = _
      exact (cKeep 72 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (72 : ℕ) ≠ 68)] using bPos.guardWord)
    · change c.mem.regs 73 = _
      exact (cKeep 73 (by decide) (by decide)).trans (by
        simpa only [Mem.setReg, Function.update_of_ne (by decide : (73 : ℕ) ≠ 68)] using bPos.fieldWidth)
    · simpa only [Mem.setReg, Function.update_self] using hOne
  have cMask : c.mem.regs 69 = .word (BitVec.ofNat w mask) := (cKeep 69 (by decide) (by decide)).trans bMask
  have cNode : InsertionHeapNode c.mem addr keyAddr L keys slots r s posWidth cap mask head := by
    refine ⟨hnode.node.copy cMem, hnode.aux, ?_, hnode.free⟩
    obtain ⟨B, hB, hSize⟩ := hnode.keyCapacity
    exact ⟨B, (congrFun cMem keyAddr).trans hB, hSize⟩
  let d := run junk insertLoadedFusionNode ω ⟨0, c.mem, .running⟩ 874
  obtain ⟨dH, dNext, dCoin, dSpace, dSizes, dOther, hSorted, R, slot, next, B, hValid, hFull, hCover, hSlot, hFree, dSelected,
      dNode, dFlags, dSize, dData, dLayout⟩ :=
    insertLoadedFusionNode_correct junk ω c.mem L head keys slots addr keyAddr x r s posWidth cap mask width k
      hword hV hComplete cNode hsep cQuery cPtr cSave hx hfresh hne hsort hcover hGap hSizing cSelectors cWidth
      hRowFit hSlotFit hsw cPos hRoom hCap hCapSlot cMask c83
  have tail : FragmentSequenceTrace junk ω 84 [loadInsertionHeader, loadProjectionSelectors, insertLoadedFusionNode]
      897 a d.mem :=
    .consChecked (by decide) (by decide) aRet bH
      (.consChecked (by decide) (by decide) bRet cH
        (.consChecked (by decide) (by decide) cRet dH (.nil _)))
  have trace : FragmentSequenceTrace junk ω 84 heapInsertionStages 959 start d.mem := atr84.append tail
  have hFirst : run junk insertHeapFusionNode ω ⟨0, m, .running⟩ 3 = ⟨3, start, .running⟩ := by
    simp [run, step, Function.iterate_succ_apply', insertHeapFusionNode, initialiseHeapInsertion,
      start, init, Mem.setReg]
  have hOut : out = ⟨3 + (linkSequence 84 3 heapInsertionStages).length, d.mem, .halted⟩ := by
    change run junk insertHeapFusionNode ω ⟨0, m, .running⟩ 963 = _
    rw [show 963 = 3 + 960 by decide, run_add_steps, hFirst]
    exact trace.haltAt junk ω 84 initialiseHeapInsertion
  have cSpace : c.mem.space = m.space := by
    unfold Mem.space
    rw [cNext, bNext, aNext, cMem]
    rfl
  have dSelectors : ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) := by
    rw [dFlags]
    exact hSelectors.copy dSize dData
  rw [hOut]
  exact ⟨rfl, dNext.trans (cNext.trans (bNext.trans aNext)), dCoin.trans (cCoin.trans (bCoin.trans aCoin)),
    dSpace.trans cSpace, dSizes.trans (blockSizes_congr cMem),
    (fun j ha hk => (dOther j ha hk).trans (congrFun cMem j)), hSorted,
    R, slot, next, B, hValid, hFull, hCover, hSlot, hFree, dSelected, dNode, dSelectors, dLayout⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem singleton_care (x i : ℕ) : rowCare ({x} : Finset ℕ) x i = false := by
  classical
  simp [rowCare, Cares]

private theorem project_false (positions : List ℕ) : project positions (fun _ => false) = 0 := by
  induction positions with
  | nil => rfl
  | cons i tail ih =>
    change 2 ^ 1 * project tail (fun _ => false) + 0 = 0
    simp [ih]

private theorem clearSingletonRows_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (x r : ℕ) :
    let o := run junk clearSingletonRows ω ⟨0, m, .running⟩ 3
    o.status = .halted ∧ o.mem.heap = m.heap ∧ o.mem.next = m.next ∧ o.mem.coin = m.coin ∧
      o.mem.regs 0 = .word (BitVec.ofNat w (pack r ([x].map fun key =>
        project L.positions (rowCare [x].toFinset key)))) ∧
      o.mem.regs 1 = .word (BitVec.ofNat w (pack r ([x].map fun key =>
        project L.positions (rowBranch [x].toFinset key)))) := by
  have hc : rowCare ({x} : Finset ℕ) x = fun _ => false := funext (singleton_care x)
  have hb : rowBranch ({x} : Finset ℕ) x = fun _ => false := by
    funext i
    simp [rowBranch, singleton_care]
  simp [run, Function.iterate_succ_apply', step, clearSingletonRows, Mem.setReg, Function.update,
    hc, hb, project_false, pack]

private theorem loadEmptyInsertBitmap_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) :
    run junk loadEmptyInsertBitmap ω ⟨0, m, .running⟩ 2 =
      ⟨1, m.setReg 0 (m.regs 69), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, loadEmptyInsertBitmap, Mem.setReg]

private def singletonStaging {w : ℕ} (m : Mem w) : Mem w :=
  (((((m.setReg 62 (m.regs 1)).setReg 69 (m.regs 0)).setReg 63 (.word 0)).setReg 65
    (.word 0)).setReg 66 (m.regs 25)).setReg 67 (.word 0)

private theorem stageSingletonInsertion_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) :
    run junk stageSingletonInsertion ω ⟨0, m, .running⟩ 7 = ⟨6, singletonStaging m, .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, stageSingletonInsertion, singletonStaging,
    Mem.setReg, Function.update]

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem insertEmptyRuntime_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w)
    (addr keyAddr x r s posWidth cap mask : ℕ) (hw : 5 ≤ w)
    (hnode : InsertionHeapNode m addr keyAddr L [] [] r s posWidth cap mask head)
    (hready : SlottedLookupReady m L [] [] keyAddr r s x)
    (hptr : m.regs 8 = .ptr addr) (hsave : m.regs 85 = .ptr addr)
    (hret : m.regs 83 ≠ .word 0) (hmask : m.regs 69 = .word (BitVec.ofNat w mask))
    (hsep : keyAddr ≠ addr) (hx : x < 2 ^ w) (hr : 0 < r) (hrs : r ≤ w)
    (hs : 0 < s) (hss : s ≤ w) (hcap : 0 < cap) (hcw : cap ≤ w) (hcs : cap ≤ 2 ^ s) :
    let out := run junk insertEmptyRuntime ω ⟨0, m, .running⟩ 140
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧
      ∃ slot next B, slot < cap ∧ out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
      InsertionHeapNode out.mem addr keyAddr L [x] [slot] r s posWidth cap next B ∧
      B.size = head.size ∧ (∀ i, 25 ≤ i → B.data i = head.data i) := by
  intro out
  let a := run junk captureExistingInsertHeader ω ⟨0, m, .running⟩ 20
  obtain ⟨aH, aHeap, aNext, aCoin, aHdr, aKeep⟩ :=
    captureExistingInsertHeader_correct junk ω m L [] [] addr keyAddr x r s (by omega) hready hptr
  let b := run junk loadEmptyInsertBitmap ω ⟨0, a.mem, .running⟩ 2
  have hb : b = ⟨1, a.mem.setReg 0 (a.mem.regs 69), .halted⟩ :=
    loadEmptyInsertBitmap_state junk ω a.mem
  have bKeep (i : ℕ) (hi : i ≠ 0) : b.mem.regs i = a.mem.regs i := by
    rw [hb]
    simp [Mem.setReg, Function.update, hi]
  have bMask : b.mem.regs 0 = .word (BitVec.ofNat w mask) := by
    rw [hb]
    simpa [Mem.setReg] using (aKeep 69 (by decide)).trans hmask
  let c := run junk takeFusionSlot ω ⟨0, b.mem, .running⟩ 9
  obtain ⟨cH, cHeap, cNext, cCoin, hselected⟩ :=
    takeFusionSlot_correct junk ω b.mem cap mask [] [] hcw hnode.free bMask
  have hn : mask ≠ 0 := hnode.free.nonzero_of_room (by simpa using hcap)
  obtain ⟨slot, next, hSlot, _, _, cSlot, cMask, hAvail⟩ := hselected.resolve_left (fun hz => hn hz.1)
  have cKeep (i : ℕ) (hi : 4 ≤ i) : c.mem.regs i = a.mem.regs i :=
    (run_preserves_high junk ω (show writesBelow takeFusionSlot 4 = true by decide)
      ⟨0, b.mem, .running⟩ 9 i hi).trans (bKeep i (by omega))
  let d := run junk stageSingletonInsertion ω ⟨0, c.mem, .running⟩ 7
  have hd : d = ⟨6, singletonStaging c.mem, .halted⟩ := stageSingletonInsertion_state junk ω c.mem
  have dMem : d.mem.heap = m.heap := by
    rw [hd, show (singletonStaging c.mem).heap = c.mem.heap by rfl, cHeap, hb]
    exact aHeap
  have dKeep (i : ℕ) (hi : i ≤ 61 ∨ i = 64 ∨ i = 68 ∨ 83 ≤ i) (hlo : 4 ≤ i) :
      d.mem.regs i = a.mem.regs i := by
    rw [hd]
    simp only [singletonStaging, Mem.setReg, Function.update_of_ne (show i ≠ 67 by omega),
      Function.update_of_ne (show i ≠ 66 by omega), Function.update_of_ne (show i ≠ 65 by omega),
      Function.update_of_ne (show i ≠ 63 by omega), Function.update_of_ne (show i ≠ 69 by omega),
      Function.update_of_ne (show i ≠ 62 by omega)]
    exact cKeep i hlo
  obtain ⟨block, hblock, hBlockSize⟩ := hnode.keyCapacity
  have dReady : NodeInsertReady d.mem L addr keyAddr x slot r s 0 0 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
      rw [dKeep _ (by omega) (by omega)]
      exact aHdr.first i hi
    · intro i hi
      have hi' : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
      rw [dKeep _ (by omega) (by omega)]
      exact aHdr.second i hi
    · exact (dKeep 56 (by decide) (by decide)).trans aHdr.mask
    · exact (dKeep 57 (by decide) (by decide)).trans aHdr.keyPointer
    · exact (dKeep 59 (by decide) (by decide)).trans aHdr.slotWidth
    · exact (dKeep 60 (by decide) (by decide)).trans aHdr.nodePointer
    · exact (dKeep 61 (by decide) (by decide)).trans aHdr.key
    · simpa [hd, singletonStaging, Mem.setReg, Function.update] using cSlot
    · simp [hd, singletonStaging, Mem.setReg, Function.update]
    · exact (dKeep 64 (by decide) (by decide)).trans aHdr.slotsWord
    · simp [hd, singletonStaging, Mem.setReg, Function.update]
    · have h25 : m.regs 25 = .word (BitVec.ofNat w r) := hready.rows 4 (by simp [fixedMatchWords])
      rw [hd]
      simpa [singletonStaging, Mem.setReg, Function.update] using
        (cKeep 25 (by decide)).trans ((aKeep 25 (by decide)).trans h25)
    · simp [hd, singletonStaging, Mem.setReg, Function.update, ones, pack]
    · rw [dKeep 68 (by decide) (by decide)]
      exact aHdr.outerReturn
  have dPrep : PreparedNodeInsert d.mem L [] [] [] [] addr keyAddr x slot r s := by
    refine ⟨hw, ⟨head, (congrFun dMem addr).trans hnode.node.header, le_trans (by decide : 20 ≤ 25) hnode.aux.size, hnode.aux.owned⟩,
      hsep, ⟨block, (congrFun dMem keyAddr).trans hblock, hSlot.trans_le hBlockSize⟩,
      hnode.node.keyBlock.copy dMem, rfl, by simp, hx, hs, hr, by simpa using hss, by simpa using hrs,
      by simp, by simp, hSlot.trans_le hcs, dReady, ?_⟩
    rw [dKeep 32 (by decide) (by decide)]
    exact aHdr.rowReturn
  let e := run junk insertPreparedSingleton ω ⟨0, d.mem, .running⟩ 98
  obtain ⟨eH, eNext, eCoin, eSpace, eSize, eOther, eSelected, eHead, old, eNode, eOld, eFrame⟩ :=
    runPreparedNodeInsert_correct junk ω d.mem L clearSingletonRows 3 [] [] [] [] addr keyAddr x slot r s
      dPrep (by decide) (by decide) (by decide) (clearSingletonRows_correct junk ω d.mem L x r)
  have oldEq : old = head := Option.some.inj (eOld.symm.trans ((congrFun dMem addr).trans hnode.node.header))
  subst old
  have eKeep (i : ℕ) (hi : 69 ≤ i) : e.mem.regs i = d.mem.regs i :=
    run_preserves_high junk ω (show writesBelow insertPreparedSingleton 69 = true by decide)
      ⟨0, d.mem, .running⟩ 98 i hi
  have eSave : e.mem.regs 85 = .ptr addr :=
    (eKeep 85 (by decide)).trans ((dKeep 85 (by decide) (by decide)).trans ((aKeep 85 (by decide)).trans hsave))
  have eMask : e.mem.regs 69 = .word (BitVec.ofNat w next) := by
    rw [eKeep 69 (by decide), hd]
    simpa [singletonStaging, Mem.setReg, Function.update] using cMask
  have eCap : ∃ B, e.mem.heap keyAddr = some B ∧ cap ≤ B.size := by
    obtain ⟨B, hB, _, _⟩ := eNode.keyBlock.contents
    have he := congrFun (eSize.trans (blockSizes_congr dMem)) keyAddr
    have hEq : B.size = block.size := by simpa [blockSizes, hB, hblock] using he
    exact ⟨B, hB, hBlockSize.trans_eq hEq.symm⟩
  let f := run junk storeInsertionFreeMask ω ⟨0, e.mem, .running⟩ 3
  obtain ⟨fH, fNext, fCoin, fSpace, fSizes, fOther, B, fNode, fSize, fTail⟩ :=
    storeInsertionFreeMask_correct junk ω e.mem L head eHead [x] [slot] addr keyAddr r s posWidth cap
      mask next hw hsep eSave eNode hnode.aux eFrame eCap hAvail eMask
  have fSelected : f.mem.regs 62 = .word (BitVec.ofNat w slot) :=
    (run_preserves_outside junk ω (show writesAmong storeInsertionFreeMask [7] = true by decide)
      ⟨0, e.mem, .running⟩ 3 62 (by decide)).trans eSelected
  have dNext : d.mem.next = m.next := by
    rw [hd]
    exact cNext.trans (by rw [hb]; exact aNext)
  have dCoin : d.mem.coin = m.coin := by
    rw [hd]
    exact cCoin.trans (by rw [hb]; exact aCoin)
  have dSpace : d.mem.space = m.space := by unfold Mem.space; rw [dNext, dMem]
  have aRet : a.mem.regs 83 ≠ .word 0 := by rwa [aKeep 83 (by decide)]
  have bRet : b.mem.regs 83 ≠ .word 0 := by rwa [bKeep 83 (by decide)]
  have cRet : c.mem.regs 83 ≠ .word 0 := by rwa [cKeep 83 (by decide)]
  have dRet : d.mem.regs 83 ≠ .word 0 := by rwa [dKeep 83 (by decide) (by decide)]
  have eRet : e.mem.regs 83 ≠ .word 0 := by rwa [eKeep 83 (by decide)]
  have dH : d.status = .halted := by rw [hd]
  have bH : b.status = .halted := by rw [hb]
  have trace : FragmentSequenceTrace junk ω 83 emptyInsertionStages 139 m f.mem :=
    .consChecked (by decide) (by decide) hret aH
      (.consChecked (by decide) (by decide) aRet bH
        (.consChecked (by decide) (by decide) bRet cH
          (.consChecked (by decide) (by decide) cRet dH
            (.consChecked (by decide) (by decide) dRet eH
              (.consChecked (by decide) (by decide) eRet fH (.nil _))))))
  have hOut : out = ⟨(linkSequence 83 0 emptyInsertionStages).length, f.mem, .halted⟩ :=
    trace.halt junk ω 83
  rw [hOut]
  exact ⟨rfl, fNext.trans (eNext.trans dNext), fCoin.trans (eCoin.trans dCoin),
    fSpace.trans (eSpace.trans dSpace), fSizes.trans (eSize.trans (blockSizes_congr dMem)),
    (fun j ha hk => (fOther j ha).trans ((eOther j ha hk).trans (congrFun dMem j))),
    slot, next, B, hSlot, fSelected, fNode, fSize, fTail⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Insert the first key from a heap pointer and query register, preserving
the empty node's projection descriptor and its selector metadata. -/
theorem insertHeapEmpty_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w)
    (addr keyAddr x r s posWidth cap mask : ℕ) (hword : 5 ≤ w)
    (hnode : InsertionHeapNode m addr keyAddr L [] [] r s posWidth cap mask head)
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hr : 0 < r) (hrs : r ≤ w) (hs : 0 < s) (hss : s ≤ w)
    (hcap : 0 < cap) (hcw : cap ≤ w) (hcs : cap ≤ 2 ^ s) :
    let out := run junk insertHeapEmpty ω ⟨0, m, .running⟩ 218
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧
      ∃ slot next B, slot < cap ∧ out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
      InsertionHeapNode out.mem addr keyAddr L [x] [slot] r s posWidth cap next B ∧
      B.size = head.size ∧ (∀ i, 25 ≤ i → B.data i = head.data i) := by
  intro out
  let init := (m.setReg 85 (m.regs 8)).setReg 84 (.word 1)
  let start := init.setReg 32 (.word 1)
  have initKeep : init.regs 8 = .ptr addr := by simpa [init, Mem.setReg, Function.update] using hptr
  have initQuery : init.regs 28 = .word (BitVec.ofNat w x) := by
    simpa [init, Mem.setReg, Function.update] using hinput
  have hOne : (Val.word (1 : BitVec w)) ≠ .word 0 := by
    intro he
    have h := congrArg BitVec.toNat (Val.word.inj he)
    change (BitVec.ofNat w 1).toNat = 0 at h
    have hw : 0 < w := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')] at h
    exact Nat.one_ne_zero h
  have startRet : start.regs 84 ≠ .word 0 := by
    simpa only [start, init, Mem.setReg, Function.update_of_ne (by decide : (84 : ℕ) ≠ 32),
      Function.update_self] using hOne
  obtain ⟨a, atr, aQuery, _, aHeap, aNext, aCoin, aKeep⟩ := loadSlottedNode_trace junk ω init L [] []
    addr keyAddr r s x head hword (hnode.node.copy rfl) initKeep initQuery
  have atr84 : FragmentSequenceTrace junk ω 84 loadSlottedNodeStages 62 start a := by
    apply atr.retarget _ startRet
    intro code hc
    have each : loadSlottedNodeStages.all (fun code => writesBelow code 84) = true := by decide
    exact writesBelow_private (List.all_eq_true.mp each code hc) (by decide)
  have aPtr : a.regs 8 = .ptr addr := (aKeep _ (Or.inl rfl)).trans initKeep
  have aRet : a.regs 84 ≠ .word 0 := by rw [aKeep _ (Or.inr (by decide))]; exact hOne
  have aSave : a.regs 85 = .ptr addr := by
    rw [aKeep _ (Or.inr (by decide))]
    simpa [init, Mem.setReg, Function.update] using hptr
  let b := run junk loadInsertionHeader ω ⟨0, a, .running⟩ 12
  obtain ⟨bH, bHeap, bNext, bCoin, bMask, bPos, b83, bKeep⟩ :=
    loadInsertionHeader_correct junk ω a head L.positions addr posWidth mask hword
      ((congrFun aHeap addr).trans hnode.node.header) aPtr hnode.aux
  have bPtr : b.mem.regs 8 = .ptr addr := (bKeep _ (Or.inl rfl)).trans aPtr
  have bQuery := aQuery.copyRange bHeap (fun i hl hh => bKeep i (Or.inr (Or.inl ⟨hl, hh⟩)))
  have bMem : b.mem.heap = m.heap := bHeap.trans aHeap
  have bRet : b.mem.regs 84 ≠ .word 0 := by rw [bKeep _ (Or.inr (Or.inr (by decide)))]; exact aRet
  have bSave : b.mem.regs 85 = .ptr addr := (bKeep _ (Or.inr (Or.inr (by decide)))).trans aSave
  have bNode : InsertionHeapNode b.mem addr keyAddr L [] [] r s posWidth cap mask head := by
    refine ⟨hnode.node.copy bMem, hnode.aux, ?_, hnode.free⟩
    obtain ⟨B, hB, hSize⟩ := hnode.keyCapacity
    exact ⟨B, (congrFun bMem keyAddr).trans hB, hSize⟩
  let c := run junk insertEmptyRuntime ω ⟨0, b.mem, .running⟩ 140
  obtain ⟨cH, cNext, cCoin, cSpace, cSizes, cOther, slot, next, B, hSlot, cSelected, cNode, cSize, cTail⟩ :=
    insertEmptyRuntime_correct junk ω b.mem L head addr keyAddr x r s posWidth cap mask
      hword bNode bQuery bPtr bSave b83 bMask hsep hx hr hrs hs hss hcap hcw hcs
  have tail : FragmentSequenceTrace junk ω 84 [loadInsertionHeader, insertEmptyRuntime] 152 a c.mem :=
    .consChecked (by decide) (by decide) aRet bH
      (.consChecked (by decide) (by decide) bRet cH (.nil _))
  have trace : FragmentSequenceTrace junk ω 84 emptyHeapInsertionStages 214 start c.mem := atr84.append tail
  have hFirst : run junk insertHeapEmpty ω ⟨0, m, .running⟩ 3 = ⟨3, start, .running⟩ := by
    simp [run, step, Function.iterate_succ_apply', insertHeapEmpty, initialiseHeapInsertion,
      start, init, Mem.setReg]
  have hOut : out = ⟨3 + (linkSequence 84 3 emptyHeapInsertionStages).length, c.mem, .halted⟩ := by
    change run junk insertHeapEmpty ω ⟨0, m, .running⟩ 218 = _
    rw [show 218 = 3 + 215 by decide, run_add_steps, hFirst]
    exact trace.haltAt junk ω 84 initialiseHeapInsertion
  have bSpace : b.mem.space = m.space := by unfold Mem.space; rw [bNext, aNext, bMem]; rfl
  rw [hOut]
  exact ⟨rfl, cNext.trans (bNext.trans aNext), cCoin.trans (bCoin.trans aCoin),
    cSpace.trans bSpace, cSizes.trans (blockSizes_congr bMem),
    (fun j ha hk => (cOther j ha hk).trans (congrFun bMem j)), slot, next, B, hSlot, cSelected, cNode, cSize, cTail⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

theorem mem_liveColumns {keys : Finset ℕ} {bit : ℕ} :
    bit ∈ liveColumns keys ↔ ∃ key ∈ keys, Cares keys key bit := by
  classical
  unfold liveColumns
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Cares]
  constructor
  · rintro ⟨k, hk, other, ⟨hne, hOther⟩, hbit⟩
    exact ⟨k, hk, other, hOther, hne, hbit⟩
  · rintro ⟨k, hk, other, hOther, hne, hbit⟩
    exact ⟨k, hk, other, ⟨hne, hOther⟩, hbit⟩

/-- There is at most one newly used bit when adding a fresh key. -/
theorem liveColumns_insert_subset {keys : Finset ℕ} {query first : ℕ}
    (hmatch : Matches keys query first) (hfresh : query ∉ keys) :
    liveColumns (insert query keys) ⊆ insert (branchBit query first) (liveColumns keys) := by
  classical
  intro bit hb
  obtain ⟨key, hk, hCare⟩ := mem_liveColumns.mp hb
  rw [Finset.mem_insert]
  rcases Finset.mem_insert.mp hk with rfl | hk
  · rcases (cares_insert_new hmatch hfresh).mp hCare with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_liveColumns.mpr ⟨first, hmatch.1, h⟩)
  · rcases (cares_insert_existing hmatch hfresh hk).mp hCare with h | ⟨h, _⟩
    · exact Or.inr (mem_liveColumns.mpr ⟨key, hk, h⟩)
    · exact Or.inl h

/-- The new discrepancy is live and all previously used positions
remain live. -/
theorem liveColumns_insert {keys : Finset ℕ} {query first : ℕ}
    (hmatch : Matches keys query first) (hfresh : query ∉ keys) :
    liveColumns (insert query keys) = insert (branchBit query first) (liveColumns keys) := by
  classical
  apply Finset.Subset.antisymm (liveColumns_insert_subset hmatch hfresh)
  intro bit hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact mem_liveColumns.mpr ⟨query, Finset.mem_insert_self _ _, (cares_insert_new hmatch hfresh).mpr (Or.inl rfl)⟩
  · obtain ⟨key, hkey, hCare⟩ := mem_liveColumns.mp hb
    exact mem_liveColumns.mpr ⟨key, Finset.mem_insert_of_mem hkey,
      (cares_insert_existing hmatch hfresh hkey).mpr (Or.inl hCare)⟩

/-- At most one fewer live columns than keys are needed. This supplies
the significant-mask capacity bound for a node without unused columns. -/
theorem liveColumns_card_le (keys : Finset ℕ) : (liveColumns keys).card ≤ keys.card - 1 := by
  classical
  induction keys using Finset.induction_on with
  | empty => simp [liveColumns]
  | @insert query keys hfresh ih =>
    by_cases hkeys : keys.Nonempty
    · obtain ⟨first, hmatch⟩ := exists_match keys hkeys query
      have hNew := Finset.card_le_card (liveColumns_insert_subset hmatch hfresh)
      have hBound := (Finset.card_insert_le (a := branchBit query first) (s := liveColumns keys))
      have hPos : 0 < keys.card := Finset.card_pos.mpr hkeys
      rw [Finset.card_insert_of_notMem hfresh]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hkeys]
      simp [liveColumns]

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- For such a node, the prospective mask fits the selector capacity
as soon as there is room for another key in the node. -/
theorem ExactColumnMask.growth_fits {L : ProjectionLayout} {keys : Finset ℕ} {query first capacity : ℕ}
    (hMask : ExactColumnMask L keys) (hmatch : Matches keys query first) (hfresh : query ∉ keys)
    (hRoom : keys.card < capacity) : (bitSupport (L.mask ||| 2 ^ branchBit query first)).card ≤ capacity := by
  classical
  let p := branchBit query first
  have hSet : bitSupport (L.mask ||| 2 ^ p) = insert p (bitSupport L.mask) := by
    ext n
    rw [mem_bitSupport, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      Finset.mem_insert, mem_bitSupport]
    simp only [decide_eq_true_eq]
    constructor <;> rintro (he | he)
    · exact Or.inr he
    · exact Or.inl he.symm
    · exact Or.inr he.symm
    · exact Or.inl he
  rw [hSet, show bitSupport L.mask = liveColumns keys from hMask, ← liveColumns_insert hmatch hfresh]
  have hCount := liveColumns_card_le (insert query keys)
  rw [Finset.card_insert_of_notMem hfresh] at hCount
  omega

/-- Complete layouts and exact masks recover the coverage invariant
for the packed row representation. -/
theorem ExactColumnMask.covers {L : ProjectionLayout} {keys : Finset ℕ}
    (hMask : ExactColumnMask L keys) (hComplete : L.Complete) : Covers keys L.positions := by
  intro key hk bit hCare
  apply (hComplete.bits bit).mpr
  apply mem_bitSupport.mp
  rw [show bitSupport L.mask = liveColumns keys from hMask]
  exact mem_liveColumns.mpr ⟨key, hk, hCare⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Remove an unused significant position without moving any retained
block or changing any shift parameter. -/
def ProjectionLayout.dropPosition (L : ProjectionLayout) (p : ℕ) : ProjectionLayout :=
  { L with mask := L.mask ^^^ 2 ^ p, positions := L.positions.erase p }

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem ExactColumnMask.insert_new {L : ProjectionLayout} {keys : Finset ℕ} {query first : ℕ}
    (h : ExactColumnMask L keys) (hm : Matches keys query first) (hf : query ∉ keys) (shift : ℕ) :
    ExactColumnMask ((L.reset (branchBit query first) shift).addPosition (branchBit query first)) (insert query keys) := by
  let p := branchBit query first
  change bitSupport (L.mask ||| 2 ^ p) = liveColumns (insert query keys)
  rw [liveColumns_insert hm hf, ← show bitSupport L.mask = liveColumns keys from h]
  ext q
  rw [Finset.mem_insert, mem_bitSupport, mem_bitSupport, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true]
  simp only [decide_eq_true_eq]
  constructor <;> rintro (he | he)
  · exact Or.inr he
  · exact Or.inl he.symm
  · exact Or.inr he.symm
  · exact Or.inl he

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem loadHeapRowGuard_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (tail : Program) (head : Block w) (addr : ℕ) (hw : 5 ≤ w)
    (hhead : m.heap addr = some head) (hsize : 20 ≤ head.size) (hptr : m.regs 8 = .ptr addr) :
    run junk (loadHeapRowGuard ++ tail) ω ⟨0, m, .running⟩ 2 =
      ⟨2, (m.setReg 7 (.word (BitVec.ofNat w 14))).setReg 24 (head.data 14), .running⟩ := by
  have h14 : 14 < 2 ^ w := (show 14 < 2 ^ (5 : ℕ) by decide).trans_le (Nat.pow_le_pow_right (by decide) hw)
  simp [run, Function.iterate_succ_apply', step, loadHeapRowGuard,
    Mem.setReg, Function.update, hptr, hhead, Nat.mod_eq_of_lt h14, show 14 < head.size by omega]

private theorem guards_word_eq_zero_iff {w r n : ℕ} (hfit : r * n ≤ w) (hr : 0 < r) :
    BitVec.ofNat w (guards r n) = 0 ↔ n = 0 := by
  have hbound : guards r n < 2 ^ w := by
    unfold guards
    apply LT.lt.trans_le _ (Nat.pow_le_pow_right (by decide) hfit)
    have hb : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
    simpa only [List.length_replicate] using pack_bound r (List.replicate n (2 ^ (r - 1))) (by intro x hx; exact (List.mem_replicate.mp hx).2 ▸ hb)
  cases n with
  | zero => simp [guards, pack]
  | succ n =>
    have hp : 0 < guards r (n + 1) := by
      simp only [guards, List.replicate_succ, pack]
      have hm := Nat.two_pow_pos (r - 1)
      omega
    constructor
    · intro he
      have hz := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound] at hz
      change guards r (n + 1) = 0 at hz
      omega
    · omega

theorem loadHeapRowGuard_eq_zero {w : ℕ} {m : Mem w} {L : ProjectionLayout}
    {keys slots : List ℕ} {addr keyAddr r s : ℕ} {head : Block w}
    (h : SlottedHeapNode m addr keyAddr L keys slots r s head)
    (hr : 0 < r) (hfit : r * keys.length ≤ w) :
    ((m.setReg 7 (.word (BitVec.ofNat w 14))).setReg 24 (head.data 14)).regs 24 = .word 0 ↔ keys = [] := by
  have hc := h.matchingWords 3 (by simp [fixedMatchWords])
  change head.data 14 = .word (BitVec.ofNat w (guards r keys.length)) at hc
  change head.data 14 = .word 0 ↔ keys = []
  rw [hc, Val.word.injEq, guards_word_eq_zero_iff hfit hr, List.length_eq_zero_iff]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem ExactColumnMask.of_growth_covered {L : ProjectionLayout} {old new : Finset ℕ}
    (h : ExactColumnMask L old) (hFull : L.Complete) (hsub : old ⊆ new)
    (hcover : Covers new L.positions) : ExactColumnMask L new := by
  ext p
  constructor
  · intro hOld
    rw [h] at hOld
    obtain ⟨key, hKey, other, hOther, hNe, hBit⟩ := mem_liveColumns.mp hOld
    exact mem_liveColumns.mpr ⟨key, hsub hKey, other, hsub hOther, hNe, hBit⟩
  · intro hp
    obtain ⟨key, hkey, hCare⟩ := mem_liveColumns.mp hp
    exact mem_bitSupport.mpr ((hFull.bits p).mp (hcover key hkey p hCare))

private theorem no_live_columns_singleton (x : ℕ) : liveColumns ({x} : Finset ℕ) = ∅ := by
  classical
  simp [liveColumns]

private theorem no_live_columns_empty : liveColumns (∅ : Finset ℕ) = ∅ := by
  classical
  simp [liveColumns]

/-- Inserting a row may change the projection mask, positions, and shifts,
while the capacity-specific parameters stay fixed. -/
structure ProjectionLayout.SameGeometry (R L : ProjectionLayout) : Prop where
  blockWidth : R.blockWidth = L.blockWidth
  pairs : R.pairs = L.pairs
  maxShift : R.maxShift = L.maxShift
  flagsWidth : R.flagsWidth = L.flagsWidth
  bitOffset : R.bitOffset = L.bitOffset

attribute [local irreducible] run

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
/-- One pointer-based insertion entry point for both empty and nonempty
nodes. Its projection mask remains exact after every successful insertion. -/
theorem insertAnyHeapFusionNode_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ)
    (addr keyAddr x r s posWidth cap mask width k : ℕ)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete) (hExact : ExactColumnMask L keys.toFinset)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hSelectors : ProjectionSelectorHeader head L.flagsWidth width (k ^ 2 / 2))
    (hsep : keyAddr ≠ addr) (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hx : x < 2 ^ w) (hfresh : x ∉ keys.toFinset) (hsort : keys.Pairwise (· < ·))
    (hBitRange : ∀ first ∈ keys, branchBit x first / L.blockWidth < 2 * L.pairs)
    (hSizing : keys ≠ [] → NovelColumnSizing w L r posWidth width k)
    (hr : 0 < r) (hRowFit : r * (keys.length + 1) ≤ w)
    (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hRoom : slots.length < cap) (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) (hSelectCap : cap ≤ k) :
    let rank := keyRank keys.toFinset x
    let newKeys := keys.take rank ++ x :: keys.drop rank
    let out := run junk insertAnyHeapFusionNode ω ⟨0, m, .running⟩ 966
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧
      (∀ j, j ≠ addr → j ≠ keyAddr → out.mem.heap j = m.heap j) ∧ newKeys.Pairwise (· < ·) ∧
      ∃ R slot next B, R.Valid w ∧ R.Complete ∧ ExactColumnMask R newKeys.toFinset ∧ R.SameGeometry L ∧ slot < cap ∧ slot ∉ slots ∧ out.mem.regs 62 = .word (BitVec.ofNat w slot) ∧
        InsertionHeapNode out.mem addr keyAddr R newKeys (slots.take rank ++ slot :: slots.drop rank)
          r s posWidth cap next B ∧ ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) := by
  intro rank newKeys out
  let a := (m.setReg 7 (.word (BitVec.ofNat w 14))).setReg 24 (head.data 14)
  have ha : run junk insertAnyHeapFusionNode ω ⟨0, m, .running⟩ 2 = ⟨2, a, .running⟩ :=
    loadHeapRowGuard_state junk ω m _ head addr hword hnode.node.header hnode.node.headerSize hptr
  have aPtr : a.regs 8 = .ptr addr := by simpa [a, Mem.setReg, Function.update] using hptr
  have aInput : a.regs 28 = .word (BitVec.ofNat w x) := by simpa [a, Mem.setReg, Function.update] using hinput
  have aNode : InsertionHeapNode a addr keyAddr L keys slots r s posWidth cap mask head :=
    ⟨hnode.node.copy rfl, hnode.aux, hnode.keyCapacity, hnode.free⟩
  have hGuardZero : a.regs 24 = .word 0 ↔ keys = [] := by
    have hfit : r * keys.length ≤ w := by rw [Nat.mul_succ] at hRowFit; omega
    exact loadHeapRowGuard_eq_zero hnode.node hr hfit
  have hSwitch := run_dispatchFragments junk ω loadHeapRowGuard insertHeapEmpty insertHeapFusionNode
    [] 24 963 a (checkLinkedFragment_sound (ret := 200) (by decide)).1
    (checkLinkedFragment_sound (ret := 200) (by decide)).1 (by decide) (by decide)
  have hOut : out = offsetConfig (2 + 1 + if a.regs 24 = .word 0 then 0 else insertHeapEmpty.length)
        (run junk (if a.regs 24 = .word 0 then insertHeapEmpty else insertHeapFusionNode) ω
          ⟨0, a, .running⟩ 963) := by
    change run junk insertAnyHeapFusionNode ω ⟨0, m, .running⟩ 966 = _
    rw [show 966 = 2 + (1 + 963) by decide, run_add_steps, ha]
    simpa only [insertAnyHeapFusionNode, List.append_nil, show loadHeapRowGuard.length = 2 by rfl] using hSwitch
  by_cases he : keys = []
  · have hs : slots = [] := List.length_eq_zero_iff.mp (hnode.node.keyBlock.length_eq.trans (by simp [he]))
    have hrw : r ≤ w := by simpa [he] using hRowFit
    have hsw' : s ≤ w := by simpa [hs] using hSlotFit
    have hCap' : 0 < cap := by simpa [hs] using hRoom
    have aEmpty : InsertionHeapNode a addr keyAddr L [] [] r s posWidth cap mask head := by
      simpa only [he, hs] using aNode
    have hE := hGuardZero.mpr he
    let b := run junk insertHeapEmpty ω ⟨0, a, .running⟩ 218
    obtain ⟨bH, bNext, bCoin, bSpace, bSizes, bOther, slot, next, B, hSlot, bSelected, bNode, bSize, bTail⟩ :=
      insertHeapEmpty_correct junk ω a L head addr keyAddr x r s posWidth cap mask
        hword aEmpty hsep aPtr aInput hx hr hrw hsw hsw' hCap' hCap hCapSlot
    have hRun : run junk insertHeapEmpty ω ⟨0, a, .running⟩ 963 = b := by
      rw [show 963 = 218 + 745 by decide, run_add_steps]
      exact run_stable _ _ _ _ (by change b.status ≠ .running; rw [bH]; decide) _
    have hEq : newKeys = [x] := by simp [newKeys, he]
    have hSlots : slots.take rank ++ slot :: slots.drop rank = [slot] := by simp [hs]
    have hMask : ExactColumnMask L newKeys.toFinset := by
      unfold ExactColumnMask at hExact ⊢
      have hOne : ([x] : List ℕ).toFinset = ({x} : Finset ℕ) := by simp
      rw [hEq, hOne, no_live_columns_singleton]
      simpa only [he, List.toFinset_nil, no_live_columns_empty] using hExact
    simp only [hOut, if_pos hE, hRun]
    refine ⟨bH, bNext, bCoin, bSpace, bSizes, bOther, by simp [hEq], L, slot, next, B,
      hV, hComplete, hMask, ⟨rfl, rfl, rfl, rfl, rfl⟩, hSlot, by simp [hs], bSelected, ?_, hSelectors.copy bSize bTail⟩
    simpa only [offsetConfig, hEq, hSlots] using bNode
  · have hNE : a.regs 24 ≠ .word 0 := fun hf => he (hGuardZero.mp hf)
    have hCard : keys.toFinset.card < k := by
      have hlen := hnode.node.keyBlock.length_eq
      exact (List.toFinset_card_le keys).trans_lt ((hlen ▸ hRoom).trans_le hSelectCap)
    have hGap (first : ℕ) (hm : Matches keys.toFinset x first) :
        let p := branchBit x first
        L.mask.testBit p = false → p / L.blockWidth < 2 * L.pairs ∧
          (bitSupport (L.mask ||| 2 ^ p)).card ≤ k :=
      fun _ => ⟨hBitRange first (List.mem_toFinset.mp hm.1), hExact.growth_fits hm hfresh hCard⟩
    obtain ⟨bH, bNext, bCoin, bSpace, bSizes, bOther, hSort, R, slot, next, B, hR, hFull, hCover, hSlot, hUnused, bSelected,
        bNode, bSelectors, bCase⟩ :=
      insertHeapFusionNode_correct junk ω a L head keys slots addr keyAddr x r s posWidth cap mask width k
        hword hV hComplete aNode hSelectors hsep aPtr aInput hx hfresh he hsort (hExact.covers hComplete)
        hGap (hSizing he) hRowFit hSlotFit hsw hRoom hCap hCapSlot
    have hSet : newKeys.toFinset = insert x keys.toFinset :=
      (sorted_key_insert_at_rank keys x hsort (fun hh => hfresh (List.mem_toFinset.mpr hh))).2.2.2
    have hMask : ExactColumnMask R newKeys.toFinset := by
      rcases bCase with rfl | ⟨first, hm, _, shift, _, rfl⟩
      · exact hExact.of_growth_covered hComplete (hSet ▸ Finset.subset_insert _ _) hCover
      · simpa only [hSet] using hExact.insert_new hm hfresh shift
    have hGeometry : R.SameGeometry L := by
      rcases bCase with rfl | ⟨first, _, _, shift, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [hOut, if_neg hNE]
    exact ⟨bH, bNext, bCoin, bSpace, bSizes, bOther, hSort, R, slot, next, B, hR, hFull, hMask, hGeometry, hSlot, hUnused, bSelected,
      bNode, bSelectors⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem SlottedPayloadBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots : List ℕ} {payloads : List (Val w)}
    (h : SlottedPayloadBlock m addr slots payloads) (he : n.heap = m.heap) :
    SlottedPayloadBlock n addr slots payloads :=
  ⟨he.symm ▸ h.contents⟩

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Store a payload at the newly claimed slot. The same single store
instruction accepts a word or an opaque pointer. -/
theorem writeSlottedPayload_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (addr : ℕ) (B : Block w) (ls hs : List ℕ) (lo hi : List (Val w))
    (slot : ℕ) (value : Val w)
    (hold : SlottedPayloadBlock m addr (ls ++ hs) (lo ++ hi))
    (hB : m.heap addr = some B) (hAlign : ls.length = lo.length)
    (hBound : slot < B.size) (hFree : slot ∉ ls ++ hs) (hWord : slot < 2 ^ w)
    (hptr : m.regs 10 = .ptr addr) (hslot : m.regs 3 = .word (BitVec.ofNat w slot))
    (hval : m.regs 11 = value) :
    let out := run junk writeFusionSlot ω ⟨0, m, .running⟩ 2
    out.status = .halted ∧ out.mem.space = m.space ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      (∀ j, j ≠ addr → out.mem.heap j = m.heap j) ∧ blockSizes out.mem = blockSizes m ∧
      SlottedPayloadBlock out.mem addr (ls ++ slot :: hs) (lo ++ value :: hi) := by
  intro out
  obtain ⟨old, hOld, hOwned, hRows⟩ := hold.contents
  have he : old = B := Option.some.inj (hOld.symm.trans hB)
  subst old
  let next : Block w := { B with data := Function.update B.data slot value }
  let mem : Mem w := { m with heap := Function.update m.heap addr (some next) }
  have hOut : out = ⟨1, mem, .halted⟩ := by
    simp [out, run, Function.iterate_succ_apply', step, writeFusionSlot, hB, hOwned, hBound, hslot,
      hptr, hval, Nat.mod_eq_of_lt hWord, mem, next]
  have hHeap : mem.heap addr = some next := by simp [mem]
  have hOther (j : ℕ) (hj : j ≠ addr) : mem.heap j = m.heap j := by simp [mem, hj]
  have hSaved : List.Forall₂ (fun s v => s < next.size ∧ next.data s = v) (ls ++ hs) (lo ++ hi) := by
    refine List.forall₂_of_length_eq_of_get hRows.length_eq ?_
    intro i h₁ h₂
    have hr := hRows.get h₁ h₂
    have hNe : (ls ++ hs)[i] ≠ slot := fun hh => hFree (hh ▸ List.getElem_mem h₁)
    exact ⟨hr.1, by simpa [next, Function.update_of_ne hNe] using hr.2⟩
  have hLeft : List.Forall₂ (fun s v => s < next.size ∧ next.data s = v) ls lo := by
    simpa only [← hAlign, List.take_left] using List.forall₂_take_append (ls ++ hs) lo hi hSaved
  have hRight : List.Forall₂ (fun s v => s < next.size ∧ next.data s = v) hs hi := by
    simpa only [← hAlign, List.drop_left] using List.forall₂_drop_append (ls ++ hs) lo hi hSaved
  have hWrite : next.data slot = value := by simp [next]
  have hRows' : List.Forall₂ (fun s v => s < next.size ∧ next.data s = v)
      (ls ++ slot :: hs) (lo ++ value :: hi) :=
    List.rel_append hLeft (.cons ⟨hBound, hWrite⟩ hRight)
  have hSpace : mem.space = m.space := by
    unfold Mem.space
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = addr
    · subst j
      simp [hHeap, hB, next]
    · rw [hOther _ hj]
  have hSize : blockSizes mem = blockSizes m := by
    funext j
    by_cases hj : j = addr
    · subst j
      simp [blockSizes, hHeap, hB, next]
    · simp [blockSizes, hOther _ hj]
  rw [hOut]
  exact ⟨rfl, hSpace, rfl, rfl, hOther, hSize, ⟨⟨next, hHeap, hOwned, hRows'⟩⟩⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem stageClaimedPayload_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    run junk stageClaimedPayload ω ⟨0, m, .running⟩ 4 =
      ⟨3, ((m.setReg 10 (m.regs 201)).setReg 3 (m.regs 62)).setReg 11 (m.regs 202), .halted⟩ := by
  simp [run, Function.iterate_succ_apply', step, stageClaimedPayload, Mem.setReg, Function.update]

attribute [local irreducible] run

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
/-- Insert a fresh key through the ordinary heap entry point, then write the
associated payload through the slot chosen by the insertion itself. -/
theorem insertFusionPayload_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (L : ProjectionLayout) (head : Block w) (keys slots : List ℕ) (payloads : List (Val w))
    (addr keyAddr dataAddr x r s posWidth cap mask width k : ℕ) (value : Val w)
    (hword : 5 ≤ w) (hV : L.Valid w) (hComplete : L.Complete) (hExact : ExactColumnMask L keys.toFinset)
    (hnode : InsertionHeapNode m addr keyAddr L keys slots r s posWidth cap mask head)
    (hSelectors : ProjectionSelectorHeader head L.flagsWidth width (k ^ 2 / 2))
    (hsep : keyAddr ≠ addr) (hdh : dataAddr ≠ addr) (hdk : dataAddr ≠ keyAddr)
    (hData : SlottedPayloadBlock m dataAddr slots payloads)
    (hCapData : ∃ block, m.heap dataAddr = some block ∧ cap ≤ block.size)
    (hptr : m.regs 8 = .ptr addr) (hinput : m.regs 28 = .word (BitVec.ofNat w x))
    (hpayPtr : m.regs 201 = .ptr dataAddr) (hpay : m.regs 202 = value)
    (hx : x < 2 ^ w) (hfresh : x ∉ keys.toFinset) (hsort : keys.Pairwise (· < ·))
    (hBitRange : ∀ first ∈ keys, branchBit x first / L.blockWidth < 2 * L.pairs)
    (hSizing : keys ≠ [] → NovelColumnSizing w L r posWidth width k)
    (hr : 0 < r) (hRowFit : r * (keys.length + 1) ≤ w)
    (hSlotFit : s * (slots.length + 1) ≤ w) (hsw : 0 < s)
    (hRoom : slots.length < cap) (hCap : cap ≤ w) (hCapSlot : cap ≤ 2 ^ s) (hSelectCap : cap ≤ k) :
    let rank := keyRank keys.toFinset x
    let newKeys := keys.take rank ++ x :: keys.drop rank
    let out := run junk insertFusionPayload ω ⟨0, m, .running⟩ 974
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ (∀ j, j ≠ addr → j ≠ keyAddr → j ≠ dataAddr → out.mem.heap j = m.heap j) ∧
      newKeys.Pairwise (· < ·) ∧
      ∃ R slot next B, R.Valid w ∧ R.Complete ∧ ExactColumnMask R newKeys.toFinset ∧ R.SameGeometry L ∧ slot < cap ∧
        InsertionHeapNode out.mem addr keyAddr R newKeys (slots.take rank ++ slot :: slots.drop rank)
          r s posWidth cap next B ∧ ProjectionSelectorHeader B R.flagsWidth width (k ^ 2 / 2) ∧
        SlottedPayloadBlock out.mem dataAddr (slots.take rank ++ slot :: slots.drop rank)
          (payloads.take rank ++ value :: payloads.drop rank) := by
  intro rank newKeys out
  let start := m.setReg 200 (.word 1)
  have h0 : w ≠ 0 := by omega
  have startRet : start.regs 200 ≠ .word 0 := by simp [start, Mem.setReg, h0]
  have startPtr : start.regs 8 = .ptr addr := by simpa [start, Mem.setReg, Function.update] using hptr
  have startInput : start.regs 28 = .word (BitVec.ofNat w x) := by
    simpa [start, Mem.setReg, Function.update] using hinput
  have startNode : InsertionHeapNode start addr keyAddr L keys slots r s posWidth cap mask head :=
    ⟨hnode.node.copy rfl, hnode.aux, hnode.keyCapacity, hnode.free⟩
  let a := run junk insertAnyHeapFusionNode ω ⟨0, start, .running⟩ 966
  obtain ⟨aH, aNext, aCoin, aSpace, aSizes, aOther, aSorted, R, slot, next, B, aV, aComplete, aExact, aGeometry, hSlot,
      hUnused, aSlot, aNode, aSelector⟩ :=
    insertAnyHeapFusionNode_correct junk ω start L head keys slots addr keyAddr x r s posWidth cap mask width k
      hword hV hComplete hExact startNode hSelectors hsep startPtr startInput hx hfresh hsort hBitRange
      hSizing hr hRowFit hSlotFit hsw hRoom hCap hCapSlot hSelectCap
  have aKeep (i : ℕ) (hi : 200 ≤ i) : a.mem.regs i = start.regs i :=
    run_preserves_high junk ω (show writesBelow insertAnyHeapFusionNode 200 = true by decide)
      ⟨0, start, .running⟩ 966 i hi
  have aRet : a.mem.regs 200 ≠ .word 0 := by rwa [aKeep 200 le_rfl]
  have aPayload : a.mem.regs 202 = value :=
    (aKeep _ (by decide)).trans (by simpa [start, Mem.setReg, Function.update] using hpay)
  have aPtr : a.mem.regs 201 = .ptr dataAddr :=
    (aKeep _ (by decide)).trans (by simpa [start, Mem.setReg, Function.update] using hpayPtr)
  let b := ((a.mem.setReg 10 (a.mem.regs 201)).setReg 3 (a.mem.regs 62)).setReg 11 (a.mem.regs 202)
  have hb : run junk stageClaimedPayload ω ⟨0, a.mem, .running⟩ 4 = ⟨3, b, .halted⟩ :=
    stageClaimedPayload_state junk ω a.mem
  have bRet : b.regs 200 ≠ .word 0 := by simpa [b, Mem.setReg, Function.update] using aRet
  obtain ⟨C, hC, hCapacity⟩ := hCapData
  have bHeap : b.heap dataAddr = some C := (aOther _ hdh hdk).trans hC
  have bData : SlottedPayloadBlock b dataAddr slots payloads := by
    obtain ⟨D, hD, hOwn, hRows⟩ := hData.contents
    exact ⟨D, (aOther _ hdh hdk).trans hD, hOwn, hRows⟩
  have hLength : slots.length = payloads.length := by
    obtain ⟨_, _, _, hRows⟩ := bData.contents
    exact hRows.length_eq
  let c := run junk writeFusionSlot ω ⟨0, b, .running⟩ 2
  obtain ⟨cH, cSpace, cNext, cCoin, cOther, cSizes, cData⟩ :=
    writeSlottedPayload_correct junk ω b dataAddr C (slots.take rank) (slots.drop rank)
      (payloads.take rank) (payloads.drop rank) slot value
      (by simpa using bData) bHeap (by simp [List.length_take, hLength]) (hSlot.trans_le hCapacity)
      (by simpa using hUnused) ((hSlot.trans_le hCap).trans Nat.lt_two_pow_self)
      (by simpa [b, Mem.setReg, Function.update] using aPtr)
      (by simpa [b, Mem.setReg, Function.update] using aSlot)
      (by simpa [b, Mem.setReg, Function.update] using aPayload)
  have cHead : c.mem.heap addr = some B := (cOther addr hdh.symm).trans aNode.node.header
  have cKeys : SlottedKeyBlock c.mem keyAddr (slots.take rank ++ slot :: slots.drop rank) newKeys := by
    have ak := aNode.node.keyBlock
    obtain ⟨K, hK, hOwn, hRows⟩ := ak.contents
    exact ⟨⟨K, (cOther keyAddr hdk.symm).trans hK, hOwn, hRows⟩, ak.distinct, ak.wordFit⟩
  have cNode : InsertionHeapNode c.mem addr keyAddr R newKeys (slots.take rank ++ slot :: slots.drop rank)
      r s posWidth cap next B := by
    have an := aNode.node
    refine ⟨⟨cHead, an.headerSize, an.firstWords, an.secondWords, an.matchingWords, an.mask,
      an.pointer, an.slotWord, an.slotWidth, cKeys⟩, aNode.aux, ?_, aNode.free⟩
    obtain ⟨K, hK, hSize⟩ := aNode.keyCapacity
    exact ⟨K, (cOther keyAddr hdk.symm).trans hK, hSize⟩
  have trace : FragmentSequenceTrace junk ω 200 payloadInsertionStages 972 start c.mem := by
    change FragmentSequenceTrace junk ω 200 [insertAnyHeapFusionNode, stageClaimedPayload, writeFusionSlot]
      (966 + (4 + (2 + 0))) start c.mem
    refine .consChecked (by decide) (by decide) startRet aH ?_
    refine .consChecked (by decide) (by decide) aRet (congrArg Config.status hb) ?_
    rw [hb]
    exact .consChecked (by decide) (by decide) bRet cH (.nil _)
  have hFirst : run junk insertFusionPayload ω ⟨0, m, .running⟩ 1 = ⟨1, start, .running⟩ := by
    simp [run, step, insertFusionPayload, payloadInsertionPrologue, start]
  have hOut : out = ⟨1 + (linkSequence 200 1 payloadInsertionStages).length, c.mem, .halted⟩ := by
    change run junk insertFusionPayload ω ⟨0, m, .running⟩ 974 = _
    rw [show 974 = 1 + 973 by decide, run_add_steps, hFirst]
    exact trace.haltAt junk ω 200 payloadInsertionPrologue
  rw [hOut]
  exact ⟨rfl, cNext.trans aNext, cCoin.trans aCoin, cSpace.trans aSpace, cSizes.trans aSizes,
    (fun j hh hk hd => (cOther j hd).trans (aOther j hh hk)), aSorted,
    R, slot, next, B, aV, aComplete, aExact, aGeometry, hSlot, cNode, aSelector, cData⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Empty projection metadata uses no significant positions and no block shifts. -/
def ProjectionLayout.empty (b p shiftLimit : ℕ) : ProjectionLayout :=
  { blockWidth := b
    pairs := p
    mask := 0
    shift := fun _ => 0
    maxShift := shiftLimit
    flagsWidth := 2 * (b + shiftLimit) + 1
    bitOffset := b + shiftLimit
    positions := [] }

/-- The finite mask and the sorted column list have the same cardinality.
This transfers the compressed trie's bound to every packed word. -/
theorem ExactColumnMask.positions_length_le {L : ProjectionLayout} {keys : Finset ℕ}
    (he : ExactColumnMask L keys) (hc : L.Complete) :
    L.positions.length ≤ keys.card - 1 := by
  have hset : L.positions.toFinset = bitSupport L.mask := by
    ext i
    rw [List.mem_toFinset, hc.bits, mem_bitSupport]
  rw [← List.toFinset_card_of_nodup (hc.sorted.imp fun h => h.ne), hset, he]
  exact liveColumns_card_le keys

/-- Keys in the layout's input span only split in represented blocks. -/
theorem ProjectionLayout.Valid.branchBit_in_span {w : ℕ} {L : ProjectionLayout} (h : L.Valid w)
    {x y : ℕ} (hx : x < 2 ^ (2 * L.blockWidth * L.pairs)) (hy : y < 2 ^ (2 * L.blockWidth * L.pairs)) :
    branchBit x y / L.blockWidth < 2 * L.pairs := by
  apply (Nat.div_lt_iff_lt_mul h.block_pos).mpr
  rw [show 2 * L.pairs * L.blockWidth = 2 * L.blockWidth * L.pairs by ring]
  have hSpan := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) h.block_pos) h.pairs_pos
  unfold branchBit
  by_cases hz : x ^^^ y = 0
  · simpa [hz] using hSpan
  · exact (Nat.log2_lt hz).mpr (Nat.xor_lt_two_pow hx hy)

theorem FusionNodeBudget.toNovelColumnSizing {w : ℕ} {L : ProjectionLayout} {r posWidth width cap k : ℕ}
    (budget : FusionNodeBudget w L r posWidth width cap k) (hv : L.Valid w) (hc : L.Complete)
    {keys : Finset ℕ} (he : ExactColumnMask L keys) (hRoom : keys.card < cap) :
    NovelColumnSizing w L r posWidth width k := by
  have hCount : L.positions.length + 1 ≤ cap := by
    have h := he.positions_length_le hc
    omega
  refine ⟨budget.shiftChoices, budget.selectorWidth, budget.selectorFit, budget.selectorOffset,
    budget.shiftRange, budget.positionWidth, budget.positionWord,
    (Nat.mul_le_mul_left _ hCount).trans budget.positionFit, budget.positionGuard, ?_,
    (Nat.mul_le_mul_left _ hCount).trans budget.factorFit, hCount.trans budget.factorCount,
    hCount.trans_lt budget.rowWidth⟩
  intro p hp
  apply LT.lt.trans _ budget.positionGuard
  have hh := (Nat.div_lt_iff_lt_mul hv.block_pos).mp (hv.support p hp).1
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def preparedPayloadRead {w : ℕ} (m : Mem w) (head : Block w) (i : ℕ) : Mem w :=
  let a := ((m.setReg 4 (.word 1)).setReg 10 (m.regs 0)).setReg 0 (.word (BitVec.ofNat w i))
  let b := (a.setReg 7 (.word (BitVec.ofNat w 18))).setReg 1 (head.data 18)
  ((b.setReg 7 (.word (BitVec.ofNat w 19))).setReg 2 (head.data 19)).setReg 3 (m.regs 89)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionSearchNode.aligned {w : ℕ} {m : Mem w} {addr dataAddr : ℕ} {keys : List ℕ}
    {payloads : List (Val w)} (h : FusionSearchNode m addr dataAddr keys payloads) :
    payloads.length = keys.length := by
  obtain ⟨_, _, _, hRows⟩ := h.payloadBlock.contents
  exact hRows.length_eq.symm.trans h.node.keyBlock.length_eq

def FusionSearchNode.copy {w : ℕ} {m a : Mem w} {addr dataAddr : ℕ} {keys : List ℕ}
    {payloads : List (Val w)} (h : FusionSearchNode m addr dataAddr keys payloads) (he : a.heap = m.heap) :
    FusionSearchNode a addr dataAddr keys payloads where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := h.keyAddr
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := ⟨(congrFun he addr).trans h.node.header, h.node.headerSize, h.node.firstWords,
    h.node.secondWords, h.node.matchingWords, h.node.mask, h.node.pointer, h.node.slotWord,
    h.node.slotWidth, h.node.keyBlock.copy he⟩
  payloadBlock := h.payloadBlock.copy he
  sorted := h.sorted
  covers := h.covers
  columnsFit := h.columnsFit
  rowWidthFit := h.rowWidthFit
  rowsFit := h.rowsFit
  slotWidthPositive := h.slotWidthPositive
  slotsFit := h.slotsFit
  slotBound := h.slotBound

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionTreeDescriptor.copy {w : ℕ} {m a : Mem w} {entry head payload : ℕ} {internal : Bool}
    (h : FusionTreeDescriptor m entry head payload internal) (he : a.heap = m.heap) :
    FusionTreeDescriptor a entry head payload internal := by
  refine ⟨?_⟩
  rw [he]
  exact h.cells

theorem FusionTreeRep.copy {w : ℕ} {m a : Mem w} {minDegree entry height upper : ℕ}
    {rows : List (ℕ × Val w)} (h : FusionTreeRep m minDegree entry height upper rows) (he : a.heap = m.heap) :
    FusionTreeRep a minDegree entry height upper rows := by
  induction h with
  | leaf desc node upperBound => exact .leaf (desc.copy he) (node.copy he) upperBound
  | branch desc node lastFence aligned enoughChildren nonempty ranges subtrees ih =>
    exact .branch (desc.copy he) (node.copy he) lastFence aligned enoughChildren nonempty ranges ih

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem FusionTreeDescriptor.copyAt {w : ℕ} {m n : Mem w} {entry addr dataAddr : ℕ} {tag : Bool}
    (h : FusionTreeDescriptor m entry addr dataAddr tag) (he : n.heap entry = m.heap entry) :
    FusionTreeDescriptor n entry addr dataAddr tag := by
  refine ⟨?_⟩
  rw [he]
  exact h.cells

def FusionSearchNode.copyAt {w : ℕ} {m n : Mem w} {addr dataAddr : ℕ} {keys : List ℕ} {values : List (Val w)}
    (h : FusionSearchNode m addr dataAddr keys values) (hhead : n.heap addr = m.heap addr)
    (hkeys : n.heap h.keyAddr = m.heap h.keyAddr) (hdata : n.heap dataAddr = m.heap dataAddr) :
    FusionSearchNode n addr dataAddr keys values where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := h.keyAddr
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := by
    refine ⟨hhead.trans h.node.header, h.node.headerSize, h.node.firstWords, h.node.secondWords,
      h.node.matchingWords, h.node.mask, h.node.pointer, h.node.slotWord, h.node.slotWidth, ?_⟩
    refine ⟨?_, h.node.keyBlock.distinct, h.node.keyBlock.wordFit⟩
    rw [hkeys]
    exact h.node.keyBlock.contents
  payloadBlock := by
    refine ⟨?_⟩
    rw [hdata]
    exact h.payloadBlock.contents
  sorted := h.sorted
  covers := h.covers
  columnsFit := h.columnsFit
  rowWidthFit := h.rowWidthFit
  rowsFit := h.rowsFit
  slotWidthPositive := h.slotWidthPositive
  slotsFit := h.slotsFit
  slotBound := h.slotBound

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionNodeBudget.copyGeometry {w : ℕ} {R L : ProjectionLayout} {r p width cap k : ℕ}
    (h : FusionNodeBudget w L r p width cap k) (hg : R.SameGeometry L) :
    FusionNodeBudget w R r p width cap k :=
  ⟨h.shiftChoices, h.selectorWidth, h.selectorFit, hg.bitOffset.symm ▸ h.selectorOffset,
    hg.maxShift.symm ▸ h.shiftRange, h.positionWidth, h.positionWord, h.positionFit,
    by simpa only [hg.blockWidth, hg.pairs] using h.positionGuard,
    hg.flagsWidth.symm ▸ h.factorFit, hg.flagsWidth.symm ▸ h.factorCount, h.rowWidth⟩

theorem WritableFusionLeaf.length_eq {w : ℕ} {m : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) : h.slots.length = rows.length := by
  simpa using h.node.node.keyBlock.length_eq

theorem WritableFusionLeaf.length_le {w : ℕ} {m : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) : rows.length ≤ h.capacity := by
  have hs : h.slots.toFinset ⊆ Finset.range h.capacity :=
    fun j hj => Finset.mem_range.mpr (h.node.free.liveFits j (List.mem_toFinset.mp hj))
  have hc := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup h.node.node.keyBlock.distinct, h.length_eq] using hc

def WritableFusionLeaf.toSearch {w : ℕ} {m : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) :
    FusionSearchNode m blocks.head blocks.payloads (rows.map Prod.fst) (rows.map Prod.snd) where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := blocks.keys
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := h.node.node
  payloadBlock := h.data
  sorted := h.sorted
  covers := h.exactMask.covers h.complete
  columnsFit := by
    have hCard : (rows.map Prod.fst).toFinset.card ≤ h.capacity :=
      (List.toFinset_card_le _).trans (by simpa using h.length_le)
    exact (h.exactMask.positions_length_le h.complete).trans_lt
      ((Nat.sub_le _ _).trans_lt (hCard.trans_lt h.budget.rowWidth))
  rowWidthFit := by
    have ht := Nat.mul_le_mul_left h.rowWidth h.positiveCapacity
    simpa only [Nat.mul_one] using ht.trans h.rowBudget
  rowsFit := by simpa using (Nat.mul_le_mul_left h.rowWidth h.length_le).trans h.rowBudget
  slotWidthPositive := h.slotWidthPositive
  slotsFit := by rw [h.length_eq]; exact (Nat.mul_le_mul_left h.slotWidth h.length_le).trans h.slotBudget
  slotBound j hj := (h.node.free.liveFits j hj).trans_le h.capacitySlot

/-- The writable certificate only reads the descriptor and its three blocks. -/
def WritableFusionLeaf.copyAt {w : ℕ} {m n : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows)
    (he : ∀ j ∈ insert entry blocks.writes, n.heap j = m.heap j) :
    WritableFusionLeaf n entry blocks upper rows where
  layout := h.layout
  head := h.head
  slots := h.slots
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  positionWidth := h.positionWidth
  capacity := h.capacity
  bitmap := h.bitmap
  selectorWidth := h.selectorWidth
  selectorSize := h.selectorSize
  descriptor := h.descriptor.copyAt (he _ (by simp))
  entrySeparate := h.entrySeparate
  keySeparate := h.keySeparate
  dataSeparate := h.dataSeparate
  payloadKeySeparate := h.payloadKeySeparate
  node := by
    have hh := he blocks.head (by simp [FusionLeafBlocks.writes])
    have hk := he blocks.keys (by simp [FusionLeafBlocks.writes])
    have hd := he blocks.payloads (by simp [FusionLeafBlocks.writes])
    refine ⟨(h.toSearch.copyAt hh hk hd).node, h.node.aux, ?_, h.node.free⟩
    rw [hk]
    exact h.node.keyCapacity
  data := by
    refine ⟨?_⟩
    rw [he blocks.payloads (by simp [FusionLeafBlocks.writes])]
    exact h.data.contents
  payloadCapacity := by rw [he blocks.payloads (by simp [FusionLeafBlocks.writes])]; exact h.payloadCapacity
  valid := h.valid
  complete := h.complete
  exactMask := h.exactMask
  selectors := h.selectors
  budget := h.budget
  positiveCapacity := h.positiveCapacity
  slotWidthPositive := h.slotWidthPositive
  capacityWord := h.capacityWord
  capacitySlot := h.capacitySlot
  capacitySelector := h.capacitySelector
  rowBudget := h.rowBudget
  slotBudget := h.slotBudget
  sorted := h.sorted
  upperBound := h.upperBound
  span := h.span

def insertLeafRow {w : ℕ} (rows : List (ℕ × Val w)) (x : ℕ) (value : Val w) : List (ℕ × Val w) :=
  let i := keyRank (rows.map Prod.fst).toFinset x
  rows.take i ++ (x, value) :: rows.drop i

theorem mem_insertLeafRow {w : ℕ} (rows : List (ℕ × Val w)) (x : ℕ) (value : Val w)
    (item : ℕ × Val w) : item ∈ insertLeafRow rows x value ↔ item = (x, value) ∨ item ∈ rows := by
  let r := keyRank (rows.map Prod.fst).toFinset x
  have hRows : item ∈ rows.take r ∨ item ∈ rows.drop r ↔ item ∈ rows := by
    rw [← List.mem_append, List.take_append_drop]
  change item ∈ rows.take r ++ (x, value) :: rows.drop r ↔ item = (x, value) ∨ item ∈ rows
  simp only [List.mem_append, List.mem_cons]
  rw [← hRows]
  tauto

private theorem stageFusionLeafInsert_state {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (entry : ℕ) (B : Block w) (hw : 5 ≤ w)
    (hHeap : m.heap entry = some B) (hSize : 3 ≤ B.size) (hPtr : m.regs 150 = .ptr entry) :
    run junk stageFusionLeafInsert ω ⟨0, m, .running⟩ 6 =
      ⟨5, ((((m.setReg 7 (.word (BitVec.ofNat w 1))).setReg 8 (B.data 1)).setReg 7
        (.word (BitVec.ofNat w 2))).setReg 201 (B.data 2)).setReg 28 (m.regs 151), .halted⟩ := by
  have h3 : 3 ≤ 2 ^ w := (show 3 ≤ 2 ^ (5 : ℕ) by decide).trans (Nat.pow_le_pow_right (by decide) hw)
  have hNat (j : ℕ) (hj : j < 3) : (BitVec.ofNat w j).toNat = j := by
    simp [Nat.mod_eq_of_lt (hj.trans_le h3)]
  simp [run, Function.iterate_succ_apply', step, stageFusionLeafInsert, Mem.setReg, Function.update,
    hPtr, hHeap, -BitVec.toNat_ofNat, hNat 1 (by decide), hNat 2 (by decide), show 1 < B.size by omega,
    show 2 < B.size by omega]

attribute [local irreducible] run

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10500000 in
/-- Insert in a leaf with room. Register 150 carries its descriptor, 151
carries the retained query, and 202 supplies the payload. The three
data blocks are the entire write footprint. -/
theorem insertFusionLeaf_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (entry upper x : ℕ) (blocks : FusionLeafBlocks) (rows : List (ℕ × Val w)) (value : Val w)
    (h : WritableFusionLeaf m entry blocks upper rows)
    (hw : 5 ≤ w) (hFits : x ≤ upper) (hFresh : x ∉ (rows.map Prod.fst).toFinset) (hRoom : rows.length < h.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 151 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionLeaf ω ⟨0, m, .running⟩ 982
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame blocks.writes m out.mem ∧
      Nonempty (WritableFusionLeaf out.mem entry blocks upper (insertLeafRow rows x value)) := by
  intro out
  let start := m.setReg 205 (.word 1)
  have hw0 : w ≠ 0 := by omega
  have startRet : start.regs 205 ≠ .word 0 := by simp [start, Mem.setReg, hw0]
  have startEntry : start.regs 150 = .ptr entry := by simpa [start, Mem.setReg, Function.update] using hEntry
  have startQuery : start.regs 151 = .word (BitVec.ofNat w x) := by
    simpa [start, Mem.setReg, Function.update] using hQuery
  have startValue : start.regs 202 = value := by simpa [start, Mem.setReg, Function.update] using hValue
  obtain ⟨D, hD, hDsize, _, hDhead, hDdata⟩ := h.descriptor.cells
  let a := ((((start.setReg 7 (.word (BitVec.ofNat w 1))).setReg 8 (D.data 1)).setReg 7
    (.word (BitVec.ofNat w 2))).setReg 201 (D.data 2)).setReg 28 (start.regs 151)
  have ha : run junk stageFusionLeafInsert ω ⟨0, start, .running⟩ 6 = ⟨5, a, .halted⟩ :=
    stageFusionLeafInsert_state junk ω start entry D hw hD hDsize startEntry
  have aRet : a.regs 205 ≠ .word 0 := by simpa [a, Mem.setReg, Function.update] using startRet
  have aPtr : a.regs 8 = .ptr blocks.head := by simpa [a, Mem.setReg, Function.update] using hDhead
  have aData : a.regs 201 = .ptr blocks.payloads := by simpa [a, Mem.setReg, Function.update] using hDdata
  have aQuery : a.regs 28 = .word (BitVec.ofNat w x) := by simpa [a, Mem.setReg, Function.update] using startQuery
  have aValue : a.regs 202 = value := by simpa [a, Mem.setReg, Function.update] using startValue
  have aNode : InsertionHeapNode a blocks.head blocks.keys h.layout (rows.map Prod.fst) h.slots
      h.rowWidth h.slotWidth h.positionWidth h.capacity h.bitmap h.head :=
    ⟨h.node.node.copy rfl, h.node.aux, h.node.keyCapacity, h.node.free⟩
  have hx : x < 2 ^ w := (hFits.trans_lt h.span).trans_le (Nat.pow_le_pow_right (by decide) h.valid.input_fit)
  have hBitRange : ∀ first ∈ rows.map Prod.fst, branchBit x first / h.layout.blockWidth < 2 * h.layout.pairs := by
    intro k hk
    obtain ⟨item, hm, rfl⟩ := List.mem_map.mp hk
    exact h.valid.branchBit_in_span (hFits.trans_lt h.span) ((h.upperBound item hm).trans_lt h.span)
  have hSize : NovelColumnSizing w h.layout h.rowWidth h.positionWidth h.selectorWidth h.selectorSize :=
    h.budget.toNovelColumnSizing h.valid h.complete h.exactMask
      ((List.toFinset_card_le _).trans_lt (by simpa using hRoom))
  have hRow : h.rowWidth * ((rows.map Prod.fst).length + 1) ≤ w :=
    (Nat.mul_le_mul_left _ (by simpa using Nat.succ_le_of_lt hRoom)).trans h.rowBudget
  have hSlot : h.slotWidth * (h.slots.length + 1) ≤ w :=
    (Nat.mul_le_mul_left _ (by simpa only [h.length_eq] using Nat.succ_le_of_lt hRoom)).trans h.slotBudget
  let b := run junk insertFusionPayload ω ⟨0, a, .running⟩ 974
  obtain ⟨bH, bNext, bCoin, bSpace, bSizes, bFrame, bSorted, R, slot, next, B, bValid, bComplete, bExact,
      bGeometry, _, bNode, bSel, bData⟩ :=
    insertFusionPayload_correct junk ω a h.layout h.head (rows.map Prod.fst) h.slots (rows.map Prod.snd)
      blocks.head blocks.keys blocks.payloads x h.rowWidth h.slotWidth h.positionWidth h.capacity h.bitmap
      h.selectorWidth h.selectorSize value hw h.valid h.complete h.exactMask aNode h.selectors h.keySeparate
      h.dataSeparate h.payloadKeySeparate (h.data.copy rfl) h.payloadCapacity aPtr aQuery aData aValue hx
      hFresh h.sorted hBitRange (fun _ => hSize) (by have hh := h.budget.rowWidth; omega)
      hRow hSlot h.slotWidthPositive (h.length_eq.symm ▸ hRoom) h.capacityWord h.capacitySlot h.capacitySelector
  have bFrame' : FusionHeapFrame blocks.writes m b.mem := by
    intro j hj
    simp only [FusionLeafBlocks.writes, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact bFrame j hj.1 hj.2.1 hj.2.2
  have bCap : ∃ C, b.mem.heap blocks.payloads = some C ∧ h.capacity ≤ C.size := by
    obtain ⟨P, hP, hPCap⟩ := h.payloadCapacity
    obtain ⟨C, hC, _, _⟩ := bData.contents
    have he := congrFun bSizes blocks.payloads
    have hPa : a.heap blocks.payloads = some P := hP
    have hEq : C.size = P.size := by simpa [blockSizes, hC, hPa] using he
    exact ⟨C, hC, hPCap.trans_eq hEq.symm⟩
  have bWritable : WritableFusionLeaf b.mem entry blocks upper (insertLeafRow rows x value) :=
    { layout := R, head := B
      slots := h.slots.take (keyRank (rows.map Prod.fst).toFinset x) ++ slot ::
        h.slots.drop (keyRank (rows.map Prod.fst).toFinset x)
      rowWidth := h.rowWidth, slotWidth := h.slotWidth, positionWidth := h.positionWidth
      capacity := h.capacity, bitmap := next, selectorWidth := h.selectorWidth, selectorSize := h.selectorSize
      descriptor := h.descriptor.copyAt (bFrame' entry h.entrySeparate)
      entrySeparate := h.entrySeparate, keySeparate := h.keySeparate, dataSeparate := h.dataSeparate
      payloadKeySeparate := h.payloadKeySeparate
      node := by simpa only [insertLeafRow, List.map_append, List.map_take, List.map_drop, List.map_cons] using bNode
      data := by simpa only [insertLeafRow, List.map_append, List.map_take, List.map_drop, List.map_cons] using bData
      payloadCapacity := bCap, valid := bValid, complete := bComplete
      exactMask := by simpa only [insertLeafRow, List.map_append, List.map_take, List.map_drop, List.map_cons] using bExact
      selectors := bSel, budget := h.budget.copyGeometry bGeometry, positiveCapacity := h.positiveCapacity
      slotWidthPositive := h.slotWidthPositive, capacityWord := h.capacityWord
      capacitySlot := h.capacitySlot, capacitySelector := h.capacitySelector, rowBudget := h.rowBudget, slotBudget := h.slotBudget
      sorted := by simpa only [insertLeafRow, List.map_append, List.map_take, List.map_drop, List.map_cons] using bSorted
      upperBound := by
        intro item hm
        rcases (mem_insertLeafRow rows x value item).mp hm with rfl | he
        · exact hFits
        · exact h.upperBound item he
      span := by simpa only [bGeometry.blockWidth, bGeometry.pairs] using h.span }
  have tr : FragmentSequenceTrace junk ω 205 leafInsertStages 980 start b.mem := by
    change FragmentSequenceTrace junk ω 205 [stageFusionLeafInsert, insertFusionPayload] (6 + (974 + 0)) start b.mem
    refine .consChecked (by decide) (by decide) startRet (congrArg Config.status ha) ?_
    rw [ha]
    exact .consChecked (by decide) (by decide) aRet bH (.nil _)
  have hFirst : run junk insertFusionLeaf ω ⟨0, m, .running⟩ 1 = ⟨1, start, .running⟩ := by
    simp [run, step, insertFusionLeaf, leafInsertPrologue, start]
  have hOut : out = ⟨1 + (linkSequence 205 1 leafInsertStages).length, b.mem, .halted⟩ := by
    change run junk insertFusionLeaf ω ⟨0, m, .running⟩ 982 = _
    rw [show 982 = 1 + 981 by decide, run_add_steps, hFirst]
    exact tr.haltAt junk ω 205 leafInsertPrologue
  rw [hOut]
  exact ⟨rfl, bNext, bCoin, bSpace, bSizes, bFrame', ⟨bWritable⟩⟩

end DynStrings.Supplement.FusionFields
 
open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (entry upper x : ℕ) (blocks : FusionLeafBlocks) (rows : List (ℕ × Val w)) (value : Val w)
    (h : WritableFusionLeaf m entry blocks upper rows)
    (hw : 5 ≤ w) (hFits : x ≤ upper) (hFresh : x ∉ (rows.map Prod.fst).toFinset) (hRoom : rows.length < h.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 151 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionLeaf ω ⟨0, m, .running⟩ 982
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame blocks.writes m out.mem ∧
      Nonempty (WritableFusionLeaf out.mem entry blocks upper (rows.take (keyRank (rows.map Prod.fst).toFinset x) ++ (x, value) ::
        rows.drop (keyRank (rows.map Prod.fst).toFinset x))) := by
  simpa only [insertLeafRow] using
    insertFusionLeaf_correct junk ω m entry upper x blocks rows value h hw hFits hFresh hRoom hEntry hQuery hValue
