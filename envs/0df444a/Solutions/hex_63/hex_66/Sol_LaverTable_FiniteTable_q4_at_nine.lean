-- Prove2me | solution 1 for LaverTable.FiniteTable.q4_at_nine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:10:13.499271+00:00
-- url     : https://prove2.me/submissions/e8d1cdf2-4f8f-4dab-b9ba-08ca124772f6

import Definitions.hex_16.hex_57.Def_LaverTable_Period

set_option autoImplicit false

open LaverTable LaverTable.FiniteTable

namespace BinaryLaverConstruction

/-- Build a row in increasing column order. After a nonzero entry, the next
entry is read from a strictly higher row. A zero entry restarts the row. -/
private def entry {s : Nat} (a : Nat) (ha : a < s) (b : Nat) :
    {v : Nat // v < s ∧ (v = 0 ∨ a < v)} :=
  if h : a = 0 then
    ⟨b % s, Nat.mod_lt _ (by omega), by omega⟩
  else
    match b with
    | 0 => ⟨0, by omega, Or.inl rfl⟩
    | j + 1 =>
      let x := entry a ha j
      if hx : x.val = 0 then
        ⟨(a + 1) % s, Nat.mod_lt _ (by omega), by
          by_cases ht : a + 1 = s
          · simp [ht]
          · rw [Nat.mod_eq_of_lt (by omega : a + 1 < s)]
            omega⟩
      else
        let hx' := x.property.2.resolve_left hx
        let y := entry x.val x.property.1 (a + 1)
        ⟨y.val, y.property.1, y.property.2.imp_right (Nat.lt_trans hx')⟩
termination_by (s - a, b)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt := x.property.2.resolve_left hx
    have hbound := x.property.1
    dsimp [x] at hlt hbound ⊢
    omega

private abbrev value {s a : Nat} (ha : a < s) (b : Nat) : Nat := (entry a ha b).val

private theorem at_row_zero {s : Nat} (hs : 0 < s) (b : Nat) :
    value hs b = b % s := by
  unfold value
  rw [entry.eq_def, dif_pos rfl]

private theorem at_column_zero {s a : Nat} (ha : a < s) : value ha 0 = 0 := by
  by_cases h : a = 0
  · subst a
    rw [at_row_zero ha, Nat.zero_mod]
  · unfold value
    rw [entry.eq_def, dif_neg h]

private theorem at_column_one {s a : Nat} (ha : a < s) : value ha 1 = (a + 1) % s := by
  by_cases h : a = 0
  · subst a
    exact at_row_zero ha 1
  · have hzero : (entry a ha 0).val = 0 := at_column_zero ha
    unfold value
    rw [entry.eq_def, dif_neg h]
    dsimp only
    rw [dif_pos hzero]

private theorem same_row {s a b : Nat} (ha : a < s) (hb : b < s) (h : a = b) (c : Nat) :
    value ha c = value hb c := by
  subst b
  rfl

private theorem step {s a : Nat} (ha : a < s) (b : Nat) :
    value ha (b + 1) = value (entry a ha b).property.1 (a + 1) := by
  by_cases ha0 : a = 0
  · subst a
    rw [at_column_one (entry 0 ha b).property.1, at_row_zero ha]
    change (b + 1) % s = (value ha b + 1) % s
    rw [at_row_zero ha, Nat.mod_add_mod]
  · have unfold_next : value ha (b + 1) =
        if hz : (entry a ha b).val = 0 then (a + 1) % s
        else value (entry a ha b).property.1 (a + 1) := by
      unfold value
      rw [entry.eq_def, dif_neg ha0]
      dsimp only
      split <;> simp_all
    rw [unfold_next]
    split
    · rename_i hz
      exact (at_row_zero (by omega : 0 < s) (a + 1)).symm.trans
        (same_row _ _ hz.symm _)
    · rfl

private theorem dec_rows {s : Nat} (P : Nat → Prop) (zero : P 0)
    (higher : ∀ a, a < s → a ≠ 0 →
      (∀ x, x < s → (x = 0 ∨ a < x) → P x) → P a) :
    ∀ a, a < s → P a := by
  intro a ha
  suffices ∀ k a, a < s → s - a = k → P a from this (s - a) a ha rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha hk
    by_cases hz : a = 0
    · simpa [hz] using zero
    · apply higher a ha hz
      rintro x hx (rfl | hg)
      · exact zero
      · exact ih (s - x) (by omega) x hx rfl

/-- Reduction modulo the old size commutes with the raw recurrence. -/
private theorem project {s a : Nat} (T : FiniteTable s) (ha : a < s * 2) (b : Nat) :
    value ha b % s = T.mul a b := by
  refine dec_rows (s := s * 2) (fun a => ∀ ha : a < s * 2, ∀ b,
    value ha b % s = T.mul a b) ?_ ?_ a ha ha b
  · intro ha b
    rw [at_row_zero ha, T.zero_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
  · intro a ha _ ih _ b
    induction b with
    | zero => rw [at_column_zero ha, T.mul_zero, Nat.zero_mod]
    | succ b hb =>
      rw [step ha b, ih _ (entry a ha b).property.1 (entry a ha b).property.2
        (entry a ha b).property.1 (a + 1), T.row_recurrence a b, ← hb]
      exact (T.mul_mod_left _ _).symm

private theorem repeat_row {s a : Nat} (ha : a < s) {p : Nat} (hp : value ha p = 0)
    (b : Nat) : value ha (p + b) = value ha b := by
  induction b with
  | zero => simpa [at_column_zero ha] using hp
  | succ b ih =>
    rw [Nat.add_succ, step ha (p + b), step ha b]
    exact same_row _ _ ih _

private theorem remainder {s a : Nat} (ha : a < s) {p : Nat} (hp : value ha p = 0)
    (b : Nat) : value ha b = value ha (b % p) := by
  have h (q r : Nat) : value ha (p * q + r) = value ha r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show p * q + p + r = p + (p * q + r) by omega, repeat_row ha hp, ih]
  simpa only [Nat.div_add_mod] using h (b / p) (b % p)

/-- A first zero in the smaller table lifts to a reset within twice its period. -/
private theorem wraps {s a : Nat} (T : FiniteTable s) (ha : a < s * 2) :
    value ha (s * 2) = 0 := by
  obtain ⟨p, hp⟩ := T.exists_firstZero a
  have hp0 := hp.1
  have hd := T.firstZero_dvd_size hp
  have reset {q : Nat} (hq : q ∣ s * 2) (h0 : value ha q = 0) : value ha (s * 2) = 0 := by
    rw [remainder ha h0, Nat.mod_eq_zero_of_dvd hq, at_column_zero ha]
  have small_zero (b : Nat) (h0 : T.mul a b = 0) : value ha b = 0 ∨ value ha b = s :=
    multiple_below_twice (entry a ha b).property.1 ((project T ha b).trans h0)
  rcases small_zero p hp.2.1 with hz | hs
  · exact reset (Nat.dvd_trans hd (Nat.dvd_mul_right _ _)) hz
  have hh : T.mul a (p + p) = 0 := (T.periodic_of_zero hp.2.1 p).trans hp.2.1
  rcases small_zero (p + p) hh with hz | he
  · apply reset _ hz
    simpa [Nat.mul_two] using Nat.mul_dvd_mul_right hd 2
  have nonzero (j : Nat) (hj : j < p) : value ha (p + (j + 1)) ≠ 0 := by
    intro hz
    by_cases hend : j + 1 = p
    · rw [hend, he] at hz
      exact (Nat.ne_of_gt T.positive) hz
    · have h := project T ha (p + (j + 1))
      rw [hz, Nat.zero_mod, T.periodic_of_zero hp.2.1] at h
      exact hp.2.2 (j + 1) (by omega) (by omega) h.symm
  have rise : ∀ j, j ≤ p → s + j ≤ value ha (p + j) := by
    intro j
    induction j with
    | zero => simp [hs]
    | succ j ih =>
      intro hj
      have lower := ih (by omega)
      let hrow := (entry a ha (p + j)).property.1
      have next : value hrow (a + 1) = 0 ∨ value ha (p + j) < value hrow (a + 1) :=
        (entry _ hrow (a + 1)).property.2
      rw [← step ha (p + j), show p + j + 1 = p + (j + 1) by omega] at next
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt lower (next.resolve_left (nonzero j (by omega))))
  have bad := rise p (Nat.le_refl _)
  rw [he] at bad
  omega

/-- The recurrence closes under left self-distributivity once each row wraps. -/
private theorem distributive {s : Nat}
    (return_zero : ∀ a, ∀ ha : a < s, value ha s = 0)
    {a b : Nat} (ha : a < s) (hb : b < s) (c : Nat) :
    value ha (value hb c) = value (entry a ha b).property.1 (value ha c) := by
  let P (a : Nat) := ∀ (ha : a < s) b (hb : b < s) c,
    value ha (value hb c) = value (entry a ha b).property.1 (value ha c)
  suffices ∀ a, a < s → P a from this a ha ha b hb c
  apply dec_rows P
  · intro ha b hb c
    change value ha (value hb c) = value (entry 0 ha b).property.1 (value ha c)
    calc
      value ha (value hb c) = value hb c := by
        rw [at_row_zero ha, Nat.mod_eq_of_lt (entry b hb c).property.1]
      _ = value hb (c % s) := remainder hb (return_zero b hb) c
      _ = value hb (value ha c) := by rw [at_row_zero ha]
      _ = value (entry 0 ha b).property.1 (value ha c) :=
        same_row _ _ (by
          change b = value ha b
          rw [at_row_zero ha, Nat.mod_eq_of_lt hb]) _
  · intro a ha _ ih ha'
    let Q (b : Nat) := ∀ (hb : b < s) c,
      value ha (value hb c) = value (entry a ha b).property.1 (value ha c)
    intro b hb c
    have all : ∀ b, b < s → Q b := by
      apply dec_rows Q
      · intro h0 c
        change value ha (value h0 c) = value (entry a ha 0).property.1 (value ha c)
        calc
          value ha (value h0 c) = value ha c := by
            rw [at_row_zero h0, ← remainder ha (return_zero a ha) c]
          _ = value h0 (value ha c) := by
            rw [at_row_zero h0, Nat.mod_eq_of_lt (entry a ha c).property.1]
          _ = value (entry a ha 0).property.1 (value ha c) :=
            same_row _ _ (at_column_zero ha).symm _
      · intro b hb _ later hb' c
        induction c with
        | zero =>
          change value ha (value hb' 0) = value (entry a ha b).property.1 (value ha 0)
          simp only [at_column_zero]
        | succ c hc =>
          have hu := (entry b hb' c).property
          have hv := (entry a ha b).property
          have hw := (entry a ha c).property
          change value ha (value hb' (c + 1)) = value hv.1 (value ha (c + 1))
          calc
            _ = value ha (value hu.1 (b + 1)) := by rw [step hb' c]
            _ = value (entry a ha (value hb' c)).property.1 (value ha (b + 1)) :=
              later _ hu.1 hu.2 hu.1 (b + 1)
            _ = value (entry (value ha b) hv.1 (value ha c)).property.1 (value ha (b + 1)) :=
              same_row _ _ hc _
            _ = value (entry (value ha b) hv.1 (value ha c)).property.1 (value hv.1 (a + 1)) :=
              congrArg (value _) (step ha b)
            _ = value hv.1 (value hw.1 (a + 1)) := (ih _ hv.1 hv.2 hv.1 _ hw.1 (a + 1)).symm
            _ = value hv.1 (value ha (c + 1)) := congrArg (value hv.1) (step ha c).symm
    exact all b hb hb c

private def singleton : FiniteTable 1 where
  positive := by decide
  op _ _ := 0
  left_distrib _ _ _ := rfl
  right_one _ := Fin.ext (by simp)

private def twice {s : Nat} (T : FiniteTable s) : FiniteTable (s * 2) where
  positive := by have := T.positive; omega
  op a b := ⟨value a.isLt b.val, (entry _ a.isLt _).property.1⟩
  left_distrib a b c := Fin.ext
    (distributive (fun _ h => wraps T h) a.isLt b.isLt c.val)
  right_one a := by
    apply Fin.ext
    change value a.isLt (1 % (s * 2)) = (a.val + 1) % (s * 2)
    have := T.positive
    rw [Nat.mod_eq_of_lt (by omega : 1 < s * 2), at_column_one a.isLt]

end BinaryLaverConstruction

open BinaryLaverConstruction

private theorem exists_finite_table (n : Nat) : Nonempty (FiniteTable (2 ^ n)) := by
  induction n with
  | zero => exact ⟨singleton⟩
  | succ n ih =>
    obtain ⟨T⟩ := ih
    exact ⟨twice T⟩

private structure RowData where
  periods : Nat
  offsets : Nat
  values : Nat

/-- Read a fixed-width field of a packed natural number. -/
private def field (width bits index : Nat) : Nat :=
  (bits / 2 ^ (width * index)) % 2 ^ width

private def rowSize (rows : RowData) (a : Nat) : Nat := field 10 rows.periods a

private def lookup (s : Nat) (rows : RowData) (a b : Nat) : Nat :=
  let a := a % s
  if a = 0 then b % s else
    field 9 rows.values (field 13 rows.offsets a + b % rowSize rows a)

private def rowValid (s : Nat) (rows : RowData) (a : Nat) : Bool :=
  if a = 0 then true else
    lookup s rows a 0 == 0 &&
      (List.range (rowSize rows (a % s))).all fun b =>
        lookup s rows a (b + 1) == lookup s rows (lookup s rows a b) (a + 1)

private theorem lookup_period (s : Nat) (rows : RowData) {a : Nat}
    (ha : a < s) (hza : a ≠ 0) (b : Nat) :
    lookup s rows a (b % rowSize rows (a % s)) = lookup s rows a b := by
  simp [lookup, Nat.mod_eq_of_lt ha, hza]

private theorem agrees {s : Nat} (T : FiniteTable s) (rows : RowData)
    (valid : (List.range s).all (rowValid s rows) = true)
    (positive : (List.range s).all (fun a => 0 < rowSize rows (a % s)) = true)
    (a b : Nat) (ha : a < s) : T.mul a b = lookup s rows a b := by
  have verified (x : Nat) (hx : x < s) : rowValid s rows x = true :=
    List.all_eq_true.mp valid x (List.mem_range.mpr hx)
  have hp (x : Nat) (hx : x < s) : 0 < rowSize rows (x % s) :=
    of_decide_eq_true (List.all_eq_true.mp positive x (List.mem_range.mpr hx))
  by_cases hza : a = 0
  · subst a
    simpa [lookup] using T.zero_mul b
  have hv := verified a ha
  simp only [rowValid, hza, if_false, Bool.and_eq_true, beq_iff_eq] at hv
  induction b with
  | zero => rw [T.mul_zero, hv.1]
  | succ b ih =>
    let p := rowSize rows (a % s)
    let r := T.mul a b
    have hstep := List.all_eq_true.mp hv.2 (b % p) (List.mem_range.mpr (Nat.mod_lt _ (hp a ha)))
    have hStep : lookup s rows a (b + 1) = lookup s rows (lookup s rows a b) (a + 1) := by
      have hep : p = rowSize rows a := by simp [p, Nat.mod_eq_of_lt ha]
      have he : (b % p + 1) % p = (b + 1) % p := by
        rw [Nat.mod_add_mod]
      have left : lookup s rows a (b % p + 1) = lookup s rows a (b + 1) := by
        simp only [lookup, Nat.mod_eq_of_lt ha, hza, if_false]
        rw [← hep, he]
      exact left ▸ (lookup_period s rows ha hza b ▸ (beq_iff_eq.mp hstep))
    rw [T.row_recurrence, hStep, ← ih]
    change T.mul r (a + 1) = lookup s rows r (a + 1)
    rcases T.row_grows a b ha with hz | hg
    · have hr : r = 0 := hz
      rw [hr, T.zero_mul]
      simp [lookup]
    · exact agrees T rows valid positive r (a + 1) (T.mul_lt a b)
termination_by s - a
decreasing_by omega

private theorem period16_iff (family : BinaryFamily) (m : Nat) :
    PeriodAtLeast16 (family m) ↔ (family m).mul 1 8 ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨p, hp⟩ := (family m).exists_firstZero 1
    have hlarge := h p hp
    exact hp.2.2 8 (by decide) (by omega) hz
  · intro h p hp
    obtain ⟨k, _, rfl⟩ := period_is_power_two family m 1 p hp
    by_cases hl : 4 ≤ k
    · exact Nat.pow_le_pow_right (n := 2) (by decide) hl
    · have hd : 2 ^ k ∣ 2 ^ 3 := Nat.pow_dvd_pow 2 (by omega)
      exact False.elim (h (((family m).firstZero_iff_mod hp 8).mpr (Nat.mod_eq_zero_of_dvd hd)))

private def data256 : RowData :=
  ⟨0x40200804008040100800804010080100401010008040100801004010100100401010020080202000804010080100401010010040101002008020200100401010010040101001004010100400802040008040100801004010100100401010020080202001004010100100401010010040101004008020400100401010010040101001004010100400802040020040101001004010100100401010040100208000804010080100401010010040101002008020200100401010010040101001004010100400802040010040101001004010100100401010040080204002004010100100401010010040101004010020800100401010010040101001004010100400802040010040101001004010100100401010040080204001004010100100401010010040101004008020400400401010010040101001004010100401002001,
   0x53ca9dd4eaa71537a9ad4cea5f52ea9654aaa4d524a915482a31517a8ad44ea1f50da85d426a034ffa7ed3ee9e74efa75d39e9af4d6a6a534a99d4cca6553229814bea5e52ea9654aea55529a92d494a495242911486a42520a8f5478a3b51d28d9464a30517287943ba1cd0de867431a17d0b684b423a10d07e82f413a07d02e7f73f99fbcfd67db3eb9f4cf9e7bf3dd9edcf667a33c99e2cf0674339f9cece6e7273919c7ce3670b3839c0cdfe6ef36f9b5cd9e68f3439a0ccfe66f335999ccc6653327992cc8e637313985cc1e58f2c69624b0a57d2bc95d4ae25612ae9564aaa54529e94d4a5a50d2849414a024f127693a49ca4d526893349924b9254928493245922a914489a43d21c90d486242120e906482a4051fa8fb47ca3a51ce8e6472a3851c08df46f23691b28d846ba34d19e8cb464a2a51508a745322891428a044fa26d13489944c225112088e44621f10f687a43ca1d50e887343921b90da86c435a19d0c686142fa13d09c84d426212108e846422a10508083f41f20e906c834419208903c81d40e206102e81640aa04502080f407202900c8024002000,
   0xff003f800ff7f3f400fc003fdf8fb003f9f8fa003fdfcfd7e3edf4f9003e000ff7c3dc00fe7c3d800ff7f3f5f0f77b3d400fc7c3d000ff7e3cc00fe7e3c800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c400f0003fde0ef003f9e0ee003fdfcfd783bddced003f1e0ec003fdf8eb003f9f8ea003fdfcfd7e3edf4f9783bddced763add4e9003e1e0e8003fdf0e7003f9f0e6003fdfcfd7c3ddecf5783bddced7439dcce5003f1f0f4783b1d0e4003fdf8f3783bdd8e3003f9f8f2783b9d8e2003fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e10038000ff7037c00fe7037800ff7f3f5c0df6f37400fc7037000ff7e36c00fe7e36800ff7f3f5f8fb7d3e5c0df6f375b8db6d36400f87036000ff7c35c00fe7c35800ff7f3f5f0f77b3d5c0df6f375b0d76b35400fc7c3d1c0dc6c35000ff7e3cdc0df6e34c00fe7e3c9c0de6e34800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5c0df6f375b8db6d365b0d76b355a8d36934400f07034000ff7833c00fe7833800ff7f3f5e0ef773b5c0df6f375a0cf6733400fc7833000ff7e32c00fe7e32800ff7f3f5f8fb7d3e5e0ef773b598cb6532400f87832000ff7c31c00fe7c31800ff7f3f5f0f77b3d5e0ef773b590c76331400fc7c3d1e0ec74391c0dc6c351a0cc6431000ff7e3cde0cf6630c00fe7e3c9e0ce6630800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130400c0003fd80bf003f980be003fdfcfd602fd7cbd003f180bc003fdf8bb003f9f8ba003fdfcfd7e3edf4f9602fd7cbd5e2ed74b9003e180b8003fdf0b7003f9f0b6003fdfcfd7c3ddecf5602fd7cbd5c2dd6cb5003f1f0f4602f170b4003fdf8f3602fd78b3003f9f8f2602f978b2003fdfcfd7e3edf4f97c3ddecf57a3cde4f1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1003c180b0003fde0af003f9e0ae003fdfcfd783bddced602fd7cbd582bd5cad003f1e0ac003fdf8ab003f9f8aa003fdfcfd7e3edf4f9783bddced562ad54a9003e1e0a8003fdf0a7003f9f0a6003fdfcfd7c3ddecf5783bddced5429d4ca5003f1f0f4783b1d0e4602f170b4582b150a4003fdf8f3782bd58a3003f9f8f2782b958a2003fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562ad54a95429d4ca55228d44a10038180a0003fdc09f003f9c09e003fdfcfd7037dbcdd602fd7cbd5027d3c9d003f1c09c003fdf89b003f9f89a003fdfcfd7e3edf4f97037dbcdd4e26d3499003e1c098003fdf097003f9f096003fdfcfd7c3ddecf57037dbcdd4c25d2c95003f1f0f470371b0d4602f170b4502713094003fdf8f37027d3893003f9f8f2702793892003fdfcfd7e3edf4f97c3ddecf57a3cde4f17037dbcdd6e36db4d96c35dacd56a34da4d1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b15027d3c9d4e26d34994c25d2c954a24d2491003c1c0d0602c14090003fde08f003f9e08e003fdfcfd783bddced7037dbcdd6823d1c8d003f1e08c003fdf88b003f9f88a003fdfcfd7e3edf4f9783bddced4622d1489003e1e088003fdf087003f9f086003fdfcfd7c3ddecf5783bddced4421d0c85003f1f0f4783b1d0e470371b0d4682311084003fdf8f37833d98c3602fd78b35823d1883003f9f8f2782391882003fdfcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad562ad54a95429d4ca55228d44a15027d3c9d4e26d34994c25d2c954a24d24914823d1c8d4622d14894421d0c854220d04810020000ff401fc00fe401f800ff7f3f5007f3f1f400fc401f000ff7e1ec00fe7e1e800ff7f3f5f8fb7d3e5007f3f1f4f87b3d1e400f8401e000ff7c1dc00fe7c1d800ff7f3f5f0f77b3d5007f3f1f4f0773b1d400fc7c3d1007c3c1d000ff7e3cd007f3e1cc00fe7e3c9007e3e1c800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5007f3f1f4f87b3d1e4f0773b1d4e873391c400f0401c000ff781bc00fe781b800ff7f3f5e0ef773b5007f3f1f4e06f371b400fc781b000ff7e1ac00fe7e1a800ff7f3f5f8fb7d3e5e0ef773b4d86b351a400f8781a000ff7c19c00fe7c19800ff7f3f5f0f77b3d5e0ef773b4d0673319400fc7c3d1e0ec74391007c3c1d0e06c3419000ff7e3cde06f3618c00fe7e3c9e06e3618800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c8633118400e04018000ff7017c00fe7017800ff7f3f5c0df6f375007f3f1f4c05f2f17400fc7017000ff7e16c00fe7e16800ff7f3f5f8fb7d3e5c0df6f374b85b2d16400f87016000ff7c15c00fe7c15800ff7f3f5f0f77b3d5c0df6f374b0572b15400fc7c3d1c0dc6c351007c3c1d0c05c2c15000ff7e3cdc05f2e14c00fe7e3c9c05e2e14800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5c0df6f375b8db6d365b0d76b355a8d369345007f3f1f4f87b3d1e4f0773b1d4e873391c4c05f2f174b85b2d164b0572b154a8532914400f07034100703014000ff7813c00fe7813800ff7f3f5e0ef773b5c0df6f375a04f2713400fc7813000ff7e12c00fe7e12800ff7f3f5f8fb7d3e5e0ef773b4984b2512400f87812000ff7c11c00fe7c11800ff7f3f5f0f77b3d5e0ef773b490472311400fc7c3d1e0ec74391c0dc6c351a04c2411000ff7e3cde0cf6630d007f3e1cce04f2610c00fe7e3c9e04e2610800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c361305007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b2512490472311488432110400c04010000ff600fc00fe600f800ff7f3f580bf5f2f5007f3f1f4803f1f0f400fc600f000ff7e0ec00fe7e0e800ff7f3f5f8fb7d3e580bf5f2f4783b1d0e400f8600e000ff7c0dc00fe7c0d800ff7f3f5f0f77b3d580bf5f2f470371b0d400fc7c3d180bc5c2d1007c3c1d0803c1c0d000ff7e3cd803f1e0cc00fe7e3c9803e1e0c800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c580bf5f2f578bb5d2e570b75b2d568b3592c5007f3f1f4f87b3d1e4f0773b1d4e873391c4803f1f0f4783b1d0e470371b0d46833190c400f0600c000ff780bc00fe780b800ff7f3f5e0ef773b580bf5f2f4602f170b400fc780b000ff7e0ac00fe7e0a800ff7f3f5f8fb7d3e5e0ef773b4582b150a400f8780a000ff7c09c00fe7c09800ff7f3f5f0f77b3d5e0ef773b450271309400fc7c3d1e0ec7439180bc5c2d0602c1409000ff7e3cde02f1608c00fe7e3c9e02e1608800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e37138580bf5f2f578bb5d2e570b75b2d568b3592c4602f170b4582b150a450271309448231108400e06008000ff7007c00fe7007800ff7f3f5c0df6f37580bf5f2f4401f0f07400fc7007000ff7e06c00fe7e06800ff7f3f5f8fb7d3e5c0df6f374381b0d06400f87006000ff7c05c00fe7c05800ff7f3f5f0f77b3d5c0df6f37430170b05400fc7c3d1c0dc6c35180bc5c2d0401c0c05000ff7e3cdc01f0e04c00fe7e3c9c01e0e04800ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5c0df6f375b8db6d365b0d76b355a8d36934580bf5f2f578bb5d2e570b75b2d568b3592c4401f0f074381b0d06430170b05428130904400f07034180b05024100703014080301004000ff7803c00fe7803800ff7f3f5e0ef773b5c0df6f375a00f0703400fc7803000ff7e02c00fe7e02800ff7f3f5f8fb7d3e5e0ef773b4180b0502400f87802000ff7c01c00fe7c01800ff7f3f5f0f77b3d5e0ef773b410070301400fc7c3d1e0ec74391c0dc6c351a00c0401000ff7e3cde0cf6630d803f1e0cc600f0600c00fe7e3c9e00e060080000⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok256 :
    (List.range 256).all (rowValid 256 data256) = true ∧
    (List.range 256).all (fun a => 0 < rowSize data256 (a % 256)) = true := by
  decide +kernel

private def data512 : RowData :=
  ⟨0x402008040080401008008040100801004010100080401008010040101001004010100200802020008040100801004010100100401010020080202001004010100100401010010040101004008020400080401008010040101001004010100200802020010040101001004010100100401010040080204001004010100100401010010040101004008020400200401010010040101001004010100401002080008040100801004010100100401010020080202001004010100100401010010040101004008020400100401010010040101001004010100400802040020040101001004010100100401010040100208001004010100100401010010040101004008020400100401010010040101001004010100400802040010040101001004010100100401010040080204004004010100100401010010040101004010021000080401008010040101001004010100200802020010040101001004010100100401010040080204001004010100100401010010040101004008020400200401010010040101001004010100401002080010040101001004010100100401010040080204001004010100100401010010040101004008020400100401010010040101001004010100400802040040040101001004010100100401010040100210001004010100100401010010040101004008020400100401010010040101001004010100400802040010040101001004010100100401010040080204004004010100100401010010040101004010021000200401010010040101001004010100401002080020040101001004010100100401010040100208002004010100100401010010040101004010020800800801010010040101001004010100401004001,
   0xca7e537297947ca2e50727b935c99e4bf257923c8fe46f22f907c82e4071fb8f5c78e3b71d38d9c6ae34719b8bdc5ae2b714b885c41e1ff0f7873c37e1af0cf857c29e13f09783bc19e0af047803bffdfeefef7e7bf1df7efb77cbbe3df0ef7f7afbcfde5ef1f74fba6dd26e8b73db9cdcd6e63721b8edc66e2b705b7edbd6ddb6cdb64db16d836b1b56daa6d4b695b48da36d13679b34d986cb3619b0ad846c1b5fdafcd7d6be35e1aeed766bab5c5adad6b6b4b565aaed566aab545aa0d4f6a73529a92d486a3b50da7ed3b69cb465a31d17e8b7453a27d12e88f437a19d0be85741ba09d02e8073e39efcf6e7af3c79e1cefe7773ab9d3ce8e73f38f9bfcdde6df32f995cc9e647313987cc2e60f2f7979cbbe5d72db965cb0e57727b939c9be4d725b92bc94e49f23f91dc8de467223909c80e3f717b8bbc5ce2df15f8adc55e2a714389fc4ee26f12788bc43e20f0c7861c2fe1770ab853c28e13f08f845c21e107073831c16e0a7013807c02e00eff77f9bfbdfd6fdb7ebbf4df9efbf7d7be9df3ef5f7a7bd2de8ef37799bcbde56f1b78bbc4de1eeff777bb7ddaedd76eab745b9adc56e0b6f5b72da96d2b685b3ad8d6c2b5f5aead556a8b535a92d3969ab4c5a5ad1d68cb455a22d01678b3a59c2ca164eb26592ac85640b1f58f2c69632b1858bac4d61eb0d585abed5f2af857babcd5e4af15782bb15d6aea574ab955c2add56daaed574ab955c2ad1566ab2558aab5558aab5552a99544aa054f2a3951aa8c545aa1d50ca855422a014fea7e53ea9e54eaa73538a9854c0a5f52f29694b2a5852ba94d4a4a515282931490a4652228d1460a2f51728a9452a28513a88d444a215102871430a1450927493a29d04e7a72d3949c94e427113869c24e0a6f53729b74daa6953489a34d1267933a99c4cda65d32c9954ca264131898a4c425e12ee9764baa5c52e096f4b725a92d29684b3a58d2be95d4ada52d28e9464a2a50528093f49f24e927293849ba4cd25e92b494a3a51ce8e6472a3851c08df46f23691b28d846ba34d19e8cb464a2a514e8a6452a28514089f44f226913289844ba24d11e88b444a1a50ce866432a1850c085f42f21690b285842ba14d09e84b424a0a504281f40f206903281840ba04d02481140820310108044002000,
   0x7fc01fe007fffdfd007f001fffe7ec01fefe7e801ffff7f7f9fbfd7e401f8007fff1f7007fbf1f6007fffdfdfc7dfedf5007f3f1f4007fff9f3007fbf9f2007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1007c001fff87bc01fef87b801ffff7f7e1eff77b401fcf87b001fffe7ac01fefe7a801ffff7f7f9fbfd7e7e1eff77b7d9ebf57a401f8f87a001fffc79c01fefc79801ffff7f7f1f7fb7d7e1eff77b7d1e7f379401fcfc7d3e1ecf479001fffe7cfe1eff678c01fefe7cbe1eef678801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f178401e0007ffc1df007fbc1de007fffdfdf077fbddd007f3c1dc007fff9db007fbf9da007fffdfdfe7eff5f9f077fbdddee76fb5d9007e3c1d8007fff1d7007fbf1d6007fffdfdfc7dfedf5f077fbdddec75fadd5007f3f1f4f0773b1d4007fff9f3f077fb9d3007fbf9f2f077bb9d2007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f077fbdddee76fb5d9ec75fadd5ea74fa5d1007c3c1d0007ffe1cf007fbe1ce007fffdfdf87bfddedf077fbddde873f9dcd007f3e1cc007fff9cb007fbf9ca007fffdfdfe7eff5f9f87bfddede672f95c9007e3e1c8007fff1c7007fbf1c6007fffdfdfc7dfedf5f87bfddede471f8dc5007f3f1f4f87b3d1e4f0773b1d4e873391c4007fff9f3f873f99c3007fbf9f2f873b99c2007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f87bfddedf67afd5e9f479fcde5f278fc5e1f077fbdddee76fb5d9ec75fadd5ea74fa5d1e873f9dcde672f95c9e471f8dc5e270f85c10070001ffe06fc01fee06f801ffff7f781bfdf6f401fce06f001fffe6ec01fefe6e801ffff7f7f9fbfd7e781bfdf6f779bbdd6e401f8e06e001fffc6dc01fefc6d801ffff7f7f1f7fb7d781bfdf6f771b7db6d401fcfc7d381bcdc6d001fffe7cf81bfde6cc01fefe7cb81bede6c801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c781bfdf6f779bbdd6e771b7db6d769b3d96c401f0e06c001fff86bc01fef86b801ffff7f7e1eff77b781bfdf6f761afd76b401fcf86b001fffe6ac01fefe6a801ffff7f7f9fbfd7e7e1eff77b759abd56a401f8f86a001fffc69c01fefc69801ffff7f7f1f7fb7d7e1eff77b751a7d369401fcfc7d3e1ecf479381bcdc6d361acd469001fffe7cfe1afd668c01fefe7cbe1aed668801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f178781bfdf6f779bbdd6e771b7db6d769b3d96c761afd76b759abd56a751a7d369749a3d168401e0e068001fff067c01fef067801ffff7f7c1dfef77781bfdf6f7419fcf67401fcf067001fffe66c01fefe66801ffff7f7f9fbfd7e7c1dfef777399bcd66401f8f066001fffc65c01fefc65801ffff7f7f1f7fb7d7c1dfef7773197cb65401fcfc7d3c1dcec75381bcdc6d3419ccc65001fffe7cfc19fce64c01fefe7cbc19ece64801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7c1dfef777b9dbed767b1d7eb757a9d3e974781bfdf6f779bbdd6e771b7db6d769b3d96c7419fcf677399bcd6673197cb6572993c964401f0f074381b0d064001fff863c01fef863801ffff7f7e1eff77b7c1dfef777a18fc763401fcf863001fffe62c01fefe62801ffff7f7f9fbfd7e7e1eff77b7198bc562401f8f862001fffc61c01fefc61801ffff7f7f1f7fb7d7e1eff77b71187c361401fcfc7d3e1ecf4793c1dcec753a18cc461001fffe7cfe1cfe670f81bfde6cf618fc660c01fefe7cbe18ec660801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f1787c1dfef777b9dbed767b1d7eb757a9d3e9747a1cfe773799cbe572791c7e371789c3e170781bfdf6f779bbdd6e771b7db6d769b3d96c761afd76b759abd56a751a7d369749a3d1687419fcf677399bcd6673197cb6572993c9647218fc7637198bc56271187c36170983c16040180007ff017f007fb017e007fffdfdc05fefd7d007f3017c007fff97b007fbf97a007fffdfdfe7eff5f9c05fefd7dbe5eef579007e30178007fff177007fbf176007fffdfdfc7dfedf5c05fefd7dbc5deed75007f3f1f4c05f2f174007fff9f3c05fef973007fbf9f2c05faf972007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1c05fefd7dbe5eef579bc5deed75ba5cee571007c30170007ffe16f007fbe16e007fffdfdf87bfddedc05fefd7db85bedd6d007f3e16c007fff96b007fbf96a007fffdfdfe7eff5f9f87bfddedb65aed569007e3e168007fff167007fbf166007fffdfdfc7dfedf5f87bfddedb459ecd65007f3f1f4f87b3d1e4c05f2f174b85b2d164007fff9f3f85bed963007fbf9f2f85bad962007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f87bfddedf67afd5e9f479fcde5f278fc5e1c05fefd7dbe5eef579bc5deed75ba5cee571b85bedd6db65aed569b459ecd65b258ec561007830160007ffc15f007fbc15e007fffdfdf077fbdddc05fefd7db057ebd5d007f3c15c007fff95b007fbf95a007fffdfdfe7eff5f9f077fbdddae56eb559007e3c158007fff157007fbf156007fffdfdfc7dfedf5f077fbdddac55ead55007f3f1f4f0773b1d4c05f2f174b0572b154007fff9f3f057eb953007fbf9f2f057ab952007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f077fbdddee76fb5d9ec75fadd5ea74fa5d1c05fefd7dbe5eef579bc5deed75ba5cee571b057ebd5dae56eb559ac55ead55aa54ea551007c3c1d0c05c2c150007ffe14f007fbe14e007fffdfdf87bfddedf077fbddde853e9d4d007f3e14c007fff94b007fbf94a007fffdfdfe7eff5f9f87bfddeda652e9549007e3e148007fff147007fbf146007fffdfdfc7dfedf5f87bfddeda451e8d45007f3f1f4f87b3d1e4f0773b1d4e85329144007fff9f3f873f99c3c05fef973b853e9943007fbf9f2f853a9942007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f87bfddedf67afd5e9f479fcde5f278fc5e1f077fbdddee76fb5d9ec75fadd5ea74fa5d1e873f9dcde672f95c9e471f8dc5e270f85c1c05fefd7dbe5eef579bc5deed75ba5cee571b85bedd6db65aed569b459ecd65b258ec561b057ebd5dae56eb559ac55ead55aa54ea551a853e9d4da652e9549a451e8d45a250e8541007030140007ff813f007fb813e007fffdfde06ff7dbdc05fefd7da04fe7d3d007f3813c007fff93b007fbf93a007fffdfdfe7eff5f9e06ff7dbd9e4ee7539007e38138007fff137007fbf136007fffdfdfc7dfedf5e06ff7dbd9c4de6d35007f3f1f4e06f371b4c05f2f174a04f27134007fff9f3e04fe7933007fbf9f2e04fa7932007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1e06ff7dbdde6ef75b9dc6df6db5da6cf65b1c05fefd7dbe5eef579bc5deed75ba5cee571a04fe7d3d9e4ee75399c4de6d359a4ce6531007c38130007ffe12f007fbe12e007fffdfdf87bfddede06ff7dbd984be5d2d007f3e12c007fff92b007fbf92a007fffdfdfe7eff5f9f87bfdded964ae5529007e3e128007fff127007fbf126007fffdfdfc7dfedf5f87bfdded9449e4d25007f3f1f4f87b3d1e4e06f371b4984b25124007fff9f3f84be5923007fbf9f2f84ba5922007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f87bfddedf67afd5e9f479fcde5f278fc5e1e06ff7dbdde6ef75b9dc6df6db5da6cf65b1984be5d2d964ae55299449e4d259248e4521007838120007ffc11f007fbc11e007fffdfdf077fbddde06ff7dbd9047e3d1d007f3c11c007fff91b007fbf91a007fffdfdfe7eff5f9f077fbddd8e46e3519007e3c118007fff117007fbf116007fffdfdfc7dfedf5f077fbddd8c45e2d15007f3f1f4f0773b1d4e06f371b4904723114007fff9f3f047e3913007fbf9f2f047a3912007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f077fbdddee76fb5d9ec75fadd5ea74fa5d1e06ff7dbdde6ef75b9dc6df6db5da6cf65b19047e3d1d8e46e35198c45e2d158a44e2511007c3c1d0e06c34190c05c2c150a04c24110007ffe10f007fbe10e007fffdfdf87bfddedf077fbddde843e1d0d007f3e10c007fff90b007fbf90a007fffdfdfe7eff5f9f87bfdded8642e1509007e3e108007fff107007fbf106007fffdfdfc7dfedf5f87bfdded8441e0d05007f3f1f4f87b3d1e4f0773b1d4e84321104007fff9f3f873f99c3e04fe79339843e1903007fbf9f2f843a1902007fffdfdfe7eff5f9fc7dfedf5fa7cfe5f1f87bfddedf67afd5e9f479fcde5f278fc5e1f077fbdddee76fb5d9ec75fadd5ea74fa5d1e873f9dcde672f95c9e471f8dc5e270f85c1e06ff7dbdde6ef75b9dc6df6db5da6cf65b1d86bf5dadd66af55a9d469f4da5d268f45a1d067f3d9dce66f3599cc65f2d95ca64f2591c863f1d8dc662f1589c461f0d85c260f0581c05fefd7dbe5eef579bc5deed75ba5cee571b85bedd6db65aed569b459ecd65b258ec561b057ebd5dae56eb559ac55ead55aa54ea551a853e9d4da652e9549a451e8d45a250e8541a04fe7d3d9e4ee75399c4de6d359a4ce6531984be5d2d964ae55299449e4d259248e45219047e3d1d8e46e35198c45e2d158a44e25118843e1d0d8642e15098441e0d058240e05010040001ff803fc01fe803f801ffff7f600ff7f3f401fc803f001fffe3ec01fefe3e801ffff7f7f9fbfd7e600ff7f3f5f8fb7d3e401f8803e001fffc3dc01fefc3d801ffff7f7f1f7fb7d600ff7f3f5f0f77b3d401fcfc7d200fc7c3d001fffe7ce00ff7e3cc01fefe7ca00fe7e3c801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c401f0803c001fff83bc01fef83b801ffff7f7e1eff77b600ff7f3f5e0ef773b401fcf83b001fffe3ac01fefe3a801ffff7f7f9fbfd7e7e1eff77b5d8eb753a401f8f83a001fffc39c01fefc39801ffff7f7f1f7fb7d7e1eff77b5d0e77339401fcfc7d3e1ecf479200fc7c3d1e0ec7439001fffe7cfe0ef7638c01fefe7cbe0ee7638801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f178600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e37138401e08038001fff037c01fef037801ffff7f7c1dfef77600ff7f3f5c0df6f37401fcf037001fffe36c01fefe36801ffff7f7f9fbfd7e7c1dfef775b8db6d36401f8f036001fffc35c01fefc35801ffff7f7f1f7fb7d7c1dfef775b0d76b35401fcfc7d3c1dcec75200fc7c3d1c0dc6c35001fffe7cfc0df6e34c01fefe7cbc0de6e34801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7c1dfef777b9dbed767b1d7eb757a9d3e974600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5c0df6f375b8db6d365b0d76b355a8d36934401f0f074200f07034001fff833c01fef833801ffff7f7e1eff77b7c1dfef777a0cf6733401fcf833001fffe32c01fefe32801ffff7f7f9fbfd7e7e1eff77b598cb6532401f8f832001fffc31c01fefc31801ffff7f7f1f7fb7d7e1eff77b590c76331401fcfc7d3e1ecf4793c1dcec753a0cc6431001fffe7cfe1cfe670e00ff7e3cde0cf6630c01fefe7cbe0ce6630801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f1787c1dfef777b9dbed767b1d7eb757a9d3e9747a1cfe773799cbe572791c7e371789c3e170600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130401c08030001ffe02fc01fee02f801ffff7f781bfdf6f600ff7f3f580bf5f2f401fce02f001fffe2ec01fefe2e801ffff7f7f9fbfd7e781bfdf6f578bb5d2e401f8e02e001fffc2dc01fefc2d801ffff7f7f1f7fb7d781bfdf6f570b75b2d401fcfc7d381bcdc6d200fc7c3d180bc5c2d001fffe7cf80bf5e2cc01fefe7cb80be5e2c801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c781bfdf6f779bbdd6e771b7db6d769b3d96c600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c580bf5f2f578bb5d2e570b75b2d568b3592c401f0e02c001fff82bc01fef82b801ffff7f7e1eff77b781bfdf6f560af572b401fcf82b001fffe2ac01fefe2a801ffff7f7f9fbfd7e7e1eff77b558ab552a401f8f82a001fffc29c01fefc29801ffff7f7f1f7fb7d7e1eff77b550a75329401fcfc7d3e1ecf479381bcdc6d160ac5429001fffe7cfe0af5628c01fefe7cbe0ae5628801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f178781bfdf6f779bbdd6e771b7db6d769b3d96c560af572b558ab552a550a75329548a35128401e0e028001fff027c01fef027801ffff7f7c1dfef77781bfdf6f5409f4f27401fcf027001fffe26c01fefe26801ffff7f7f9fbfd7e7c1dfef775389b4d26401f8f026001fffc25c01fefc25801ffff7f7f1f7fb7d7c1dfef77530974b25401fcfc7d3c1dcec75381bcdc6d1409c4c25001fffe7cfc09f4e24c01fefe7cbc09e4e24801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7c1dfef777b9dbed767b1d7eb757a9d3e974781bfdf6f779bbdd6e771b7db6d769b3d96c5409f4f275389b4d26530974b25528934924401f0f074381b0d064200f07034180b05024001fff823c01fef823801ffff7f7e1eff77b7c1dfef777a08f4723401fcf823001fffe22c01fefe22801ffff7f7f9fbfd7e7e1eff77b5188b4522401f8f822001fffc21c01fefc21801ffff7f7f1f7fb7d7e1eff77b510874321401fcfc7d3e1ecf4793c1dcec753a08c4421001fffe7cfe1cfe670f80bf5e2cd608f4620c01fefe7cbe08e4620801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f1787c1dfef777b9dbed767b1d7eb757a9d3e9747a1cfe773799cbe572791c7e371789c3e170781bfdf6f779bbdd6e771b7db6d769b3d96c761afd76b759abd56a751a7d369749a3d1687419fcf677399bcd6673197cb6572993c9647218fc7637198bc56271187c36170983c160600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab552a550a75329548a351285409f4f275389b4d26530974b255289349245208f47235188b4522510874321508834120401808020001ffc01fc01fec01f801ffff7f7017fbf5f600ff7f3f5007f3f1f401fcc01f001fffe1ec01fefe1e801ffff7f7f9fbfd7e7017fbf5f4f87b3d1e401f8c01e001fffc1dc01fefc1d801ffff7f7f1f7fb7d7017fbf5f4f0773b1d401fcfc7d3017cbc5d200fc7c3d1007c3c1d001fffe7cf007f3e1cc01fefe7cb007e3e1c801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7017fbf5f6f97bbd5e6f177bb5d6e973b95c600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5007f3f1f4f87b3d1e4f0773b1d4e873391c401f0c01c001fff81bc01fef81b801ffff7f7e1eff77b7017fbf5f4e06f371b401fcf81b001fffe1ac01fefe1a801ffff7f7f9fbfd7e7e1eff77b4d86b351a401f8f81a001fffc19c01fefc19801ffff7f7f1f7fb7d7e1eff77b4d0673319401fcfc7d3e1ecf4793017cbc5d0e06c3419001fffe7cfe06f3618c01fefe7cbe06e3618801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f1787017fbf5f6f97bbd5e6f177bb5d6e973b95c4e06f371b4d86b351a4d06733194c8633118401e0c018001fff017c01fef017801ffff7f7c1dfef777017fbf5f4c05f2f17401fcf017001fffe16c01fefe16801ffff7f7f9fbfd7e7c1dfef774b85b2d16401f8f016001fffc15c01fefc15801ffff7f7f1f7fb7d7c1dfef774b0572b15401fcfc7d3c1dcec753017cbc5d0c05c2c15001fffe7cfc05f2e14c01fefe7cbc05e2e14801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7c1dfef777b9dbed767b1d7eb757a9d3e9747017fbf5f6f97bbd5e6f177bb5d6e973b95c4c05f2f174b85b2d164b0572b154a8532914401f0f07430170b054200f07034100703014001fff813c01fef813801ffff7f7e1eff77b7c1dfef777a04f2713401fcf813001fffe12c01fefe12801ffff7f7f9fbfd7e7e1eff77b4984b2512401f8f812001fffc11c01fefc11801ffff7f7f1f7fb7d7e1eff77b490472311401fcfc7d3e1ecf4793c1dcec753a04c2411001fffe7cfe1cfe670f007f3e1cce04f2610c01fefe7cbe04e2610801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f1787c1dfef777b9dbed767b1d7eb757a9d3e9747a1cfe773799cbe572791c7e371789c3e1707017fbf5f6f97bbd5e6f177bb5d6e973b95c6e16fb75b6d96bb55a6d167b3596c963b1586c15faf576b95bad566b157ab556a953a9546a14fa7536994ba55269147a35168943a150600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c361305007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b2512490472311488432110401c0c050200c04010001ffe00fc01fee00f801ffff7f781bfdf6f7017fbf5f6803f1f0f401fce00f001fffe0ec01fefe0e801ffff7f7f9fbfd7e781bfdf6f4783b1d0e401f8e00e001fffc0dc01fefc0d801ffff7f7f1f7fb7d781bfdf6f470371b0d401fcfc7d381bcdc6d3017cbc5d2803c1c0d001fffe7cf813f9e4ce00ff7e3cd803f1e0cc01fefe7cb803e1e0c801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c781bfdf6f779bbdd6e771b7db6d769b3d96c7017fbf5f6f97bbd5e6f177bb5d6e973b95c6813f9f4f6793b9d4e671379b4d66933994c600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c580bf5f2f578bb5d2e570b75b2d568b3592c5007f3f1f4f87b3d1e4f0773b1d4e873391c4803f1f0f4783b1d0e470371b0d46833190c401f0e04c200f0600c001fff80bc01fef80b801ffff7f7e1eff77b781bfdf6f6602f170b401fcf80b001fffe0ac01fefe0a801ffff7f7f9fbfd7e7e1eff77b4582b150a401f8f80a001fffc09c01fefc09801ffff7f7f1f7fb7d7e1eff77b450271309401fcfc7d3e1ecf479381bcdc6d2602c1409001fffe7cfe12f9648e00ff7e3cde02f1608c01fefe7cbe02e1608801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7e1eff77b7d9ebf57a7d1e7f3797c9e3f178781bfdf6f779bbdd6e771b7db6d769b3d96c6612f974b6592b954a651279349649239148600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e37138580bf5f2f578bb5d2e570b75b2d568b3592c4602f170b4582b150a450271309448231108401e0e048200e06008001fff007c01fef007801ffff7f7c1dfef77781bfdf6f6401f0f07401fcf007001fffe06c01fefe06801ffff7f7f9fbfd7e7c1dfef774381b0d06401f8f006001fffc05c01fefc05801ffff7f7f1f7fb7d7c1dfef77430170b05401fcfc7d3c1dcec75381bcdc6d2401c0c05001fffe7cfc11f8e44e00ff7e3cdc01f0e04c01fefe7cbc01e0e04801ffff7f7f9fbfd7e7f1f7fb7d7e9f3f97c7c1dfef777b9dbed767b1d7eb757a9d3e974781bfdf6f779bbdd6e771b7db6d769b3d96c6411f8f476391b8d46631178b45629138944600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5c0df6f375b8db6d365b0d76b355a8d36934580bf5f2f578bb5d2e570b75b2d568b3592c4401f0f074381b0d06430170b05428130904401f0f074381b0d06430170b054281309044200f07034180b05024100703014080301004001fff843e00ff7803c01fef803801ffff7f7e1eff77b7c1dfef777a10f0703401fcf803001fffe02c01fefe02801ffff7f7f9fbfd7e7e1eff77b4180b0502401f8f802001fffc01c01fefc01801ffff7f7f1f7fb7d7e1eff77b410070301401fcfc7d3e1ecf4793c1dcec753a00c0401001fffe7cfe1cfe670f813f9e4ce610f0600c01fefe7cbe10e8640a00fe7e3c9e00e060080000⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ok512 :
    (List.range 512).all (rowValid 512 data512) = true ∧
    (List.range 512).all (fun a => 0 < rowSize data512 (a % 512)) = true := by
  decide +kernel

theorem solution : ∃ family : BinaryFamily, Q4At family 9 := by
  let family : BinaryFamily := fun n => Classical.choice (exists_finite_table n)
  have h8 : (family 8).mul 1 8 = 0 := by
    rw [agrees (family 8) data256 ok256.1 ok256.2 1 8 (by decide)]
    decide
  have h9 : (family 9).mul 1 8 = 256 := by
    rw [agrees (family 9) data512 ok512.1 ok512.2 1 8 (by decide)]
    decide
  refine ⟨family, (period16_iff family 9).mpr (by rw [h9]; decide), ?_⟩
  intro k hk h
  have hd : 2 ^ k ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
  have hz : (family k).mul 1 8 = 0 := by
    rw [← (family 8).projection (family k) hd, h8, Nat.zero_mod]
  exact (period16_iff family k).mp h hz
