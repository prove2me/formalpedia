-- Prove2me | solution 1 for CatalyticNC2.l1_prim_add
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:34:53.851249+00:00
-- url     : https://prove2.me/submissions/4e12ded3-5462-4605-8810-c4273fae1640
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec
import Definitions.hex_4c.hex_a4.Def_CatalyticNC2_OrderC
import Definitions.hex_c3.hex_68.Def_CatalyticNC2_OrderAlg
import Theorems.hex_fb.hex_5f.Thm_CatalyticNC2_l1_level_bit
import Theorems.hex_53.hex_21.Thm_CatalyticNC2_l1_code_check
import Theorems.hex_09.hex_15.Thm_CatalyticNC2_ordC_balanced
import Theorems.hex_e8.hex_51.Thm_CatalyticNC2_setCode_characterization
import Theorems.hex_cc.hex_81.Thm_CatalyticNC2_endCuts_eq_filter
import Theorems.hex_30.hex_7a.Thm_CatalyticNC2_stateNum_facts

/-!
# `l1_prim_add`: adding one level of pivot operators into a bank

A reduction of the contract `l1_prim_add` to the two component contracts `l1_level_bit` (one
bit of a level operator, read off the current tape) and `l1_code_check` (recognising the codes
of the sets of a level).  The program enumerates, for every gate, all set codes and all codes
of cut states, asks the level-bit child for the bit and xors it into the cell of the bank
(interior levels), or xors the readout bit into the next buffer (top level).
-/

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolPrimAdd

/-! ### Pure layer: codes of sets and of cut states -/

theorem two_pow_succ_sub (b : ℕ) : 2 ^ (b + 1) - 1 + 1 = 2 ^ (b + 1) :=
  Nat.sub_add_cancel Nat.one_le_two_pow

/-- The code of a set: its end cuts read as a number in base `2 ^ (b + 1)`. -/
def code (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) : ℕ :=
  Nat.ofDigits (2 ^ (b + 1)) (endCuts X)

/-- The code of cut states at the end cuts of `X`, in base `2 ^ b`. -/
noncomputable def stc (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) : ℕ :=
  Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
    stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩))

/-- The digit condition computed by the code-check child. -/
def CCond (b j e : ℕ) : Prop :=
  ((Nat.digits (2 ^ (b + 1) - 1 + 1) e).length % 2 = 0 ∧
    (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ≤ 128 ∧
    (Nat.digits (2 ^ (b + 1) - 1 + 1) e).Pairwise (· < ·) ∧
    (∑ c ∈ Finset.range (2 ^ (b + 1) - 1 + 1),
      if (((Nat.digits (2 ^ (b + 1) - 1 + 1) e).filter (· ≤ c)).length % 2 = 1 ∧
        c < 2 ^ (b + 1) - 1) then 1 else 0) = 2 ^ j - 1)

theorem endCuts_lt {w : ℕ} (X : Finset (Fin w)) : ∀ c ∈ endCuts X, c < w + 1 := by
  intro c hc
  rw [endCuts_eq_filter] at hc
  exact List.mem_range.1 (List.mem_filter.1 hc).1

theorem endCuts_sorted {w : ℕ} (X : Finset (Fin w)) : (endCuts X).Pairwise (· < ·) := by
  rw [endCuts_eq_filter]
  exact List.pairwise_lt_range.filter _

theorem endCuts_nodup {w : ℕ} (X : Finset (Fin w)) : (endCuts X).Nodup :=
  (endCuts_sorted X).imp (fun h => Nat.ne_of_lt h)

theorem flatMap_pair_even (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [p.1, p.2]).length % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

theorem endCuts_even {w : ℕ} (X : Finset (Fin w)) : (endCuts X).length % 2 = 0 := by
  unfold endCuts
  exact flatMap_pair_even _

theorem getLast_ne_zero (l : List ℕ) (hs : l.Pairwise (· < ·)) (he : l.length % 2 = 0)
    (h : l ≠ []) : l.getLast h ≠ 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl h
  · simp at he
  · have hm : (a :: b :: t).getLast h ∈ b :: t := by
      rw [List.getLast_cons (by simp)]; exact List.getLast_mem _
    have := (List.pairwise_cons.1 hs).1 _ hm
    omega

theorem digits_code (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) :
    Nat.digits (2 ^ (b + 1)) (code b X) = endCuts X := by
  have h1 : 1 < 2 ^ (b + 1) := Nat.one_lt_two_pow (by omega)
  refine Nat.digits_ofDigits _ h1 _ (fun c hc => ?_)
    (getLast_ne_zero _ (endCuts_sorted X) (endCuts_even X))
  have := endCuts_lt X c hc
  omega

theorem code_iff (b j e : ℕ) :
    (∃ X : Finset (Fin (2 ^ (b + 1) - 1)), InLevel j X ∧ code b X = e) ↔ CCond b j e := by
  have h1 : 1 < 2 ^ (b + 1) := Nat.one_lt_two_pow (by omega)
  have h := setCode_characterization (2 ^ (b + 1) - 1) j e (by omega)
  constructor
  · rintro ⟨X, hX, he⟩
    refine h.1 ⟨X, hX, ?_⟩
    rw [two_pow_succ_sub]; exact he
  · intro hc
    obtain ⟨X, hX, he⟩ := h.2 hc
    refine ⟨X, hX, ?_⟩
    rw [two_pow_succ_sub] at he; exact he

theorem digits_len (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) :
    (Nat.digits (2 ^ (b + 1) - 1 + 1) (code b X)).length = (endCuts X).length := by
  rw [two_pow_succ_sub, digits_code]

theorem endCuts_len_le {b j : ℕ} {X : Finset (Fin (2 ^ (b + 1) - 1))} (hX : InLevel j X) :
    (endCuts X).length ≤ 128 := by
  have h := ((code_iff b j (code b X)).1 ⟨X, hX, rfl⟩).2.1
  rw [digits_len] at h
  exact h

/-- `E ^ 128`: the number of set codes. -/
def EE (b : ℕ) : ℕ := (2 ^ (b + 1)) ^ 128

/-- `W ^ 128`: the number of state codes. -/
def WW (b : ℕ) : ℕ := (2 ^ b) ^ 128

theorem code_lt {b j : ℕ} {X : Finset (Fin (2 ^ (b + 1) - 1))} (hX : InLevel j X) :
    code b X < EE b := by
  have h1 : 1 < 2 ^ (b + 1) := Nat.one_lt_two_pow (by omega)
  calc code b X < (2 ^ (b + 1)) ^ (endCuts X).length :=
        Nat.ofDigits_lt_base_pow_length h1 (fun c hc => by
          have := endCuts_lt X c hc
          omega)
    _ ≤ EE b := Nat.pow_le_pow_right (by omega) (endCuts_len_le hX)

theorem stc_lt {b : ℕ} (hb : 1 ≤ b) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) : stc b X σ < (2 ^ b) ^ (endCuts X).length := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ b)
    (l := (endCuts X).map fun c => stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩))
    (Nat.one_lt_two_pow (by omega)) (fun d hd => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hd
      exact (stateNum_facts b).1 _)
  rw [List.length_map] at h
  exact h

theorem stc_lt_WW {b j : ℕ} (hb : 1 ≤ b) {X : Finset (Fin (2 ^ (b + 1) - 1))}
    (hX : InLevel j X) (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) : stc b X σ < WW b :=
  lt_of_lt_of_le (stc_lt hb X σ) (Nat.pow_le_pow_right (by positivity) (endCuts_len_le hX))

theorem digits_pad (B : ℕ) (hB : 0 < B) : ∀ (len m : ℕ), m < B ^ len →
    ∃ ds : List ℕ, ds.length = len ∧ (∀ d ∈ ds, d < B) ∧ Nat.ofDigits B ds = m := by
  intro len
  induction len with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    exact ⟨[], rfl, by simp, by simp [hm0]⟩
  | succ len ih =>
    intro m hm
    obtain ⟨ds, h1, h2, h3⟩ := ih (m / B) (by
      rw [Nat.div_lt_iff_lt_mul hB]; rw [pow_succ] at hm; exact hm)
    refine ⟨(m % B) :: ds, by simp [h1], ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact Nat.mod_lt _ hB
      · exact h2 d hd
    · rw [Nat.ofDigits_cons, h3]
      simpa using Nat.mod_add_div m B

theorem exists_sigma (b : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (sc : ℕ)
    (h : sc < (2 ^ b) ^ (endCuts X).length) :
    ∃ σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b), stc b X σ = sc := by
  obtain ⟨ds, h1, h2, h3⟩ := digits_pad (2 ^ b) (by positivity) _ sc h
  have hsur := (stateNum_facts b).2.2.1
  let q : ℕ → Fin (2 ^ b) := fun m =>
    if hm : m < 2 ^ b then (hsur m hm).choose else ⟨0, by positivity⟩
  have hq : ∀ m, m < 2 ^ b → stateNum b (q m) = m := fun m hm => by
    simp only [q, dif_pos hm]
    exact (hsur m hm).choose_spec
  refine ⟨fun c => q (ds.getD ((endCuts X).idxOf c.val) 0), ?_⟩
  unfold stc
  rw [← h3]
  congr 1
  apply List.ext_getElem
  · rw [List.length_map, h1]
  · intro i hi1 hi2
    have hlt : i < (endCuts X).length := by rw [List.length_map] at hi1; exact hi1
    have hc := endCuts_lt X _ (List.getElem_mem hlt)
    have hmin : min (endCuts X)[i] (2 ^ (b + 1) - 1) = (endCuts X)[i] := by omega
    have hidx : (endCuts X).idxOf (endCuts X)[i] = i := (endCuts_nodup X).idxOf_getElem i hlt
    rw [List.getElem_map]
    show stateNum b (q (ds.getD ((endCuts X).idxOf (min (endCuts X)[i] (2 ^ (b + 1) - 1))) 0)) =
      ds[i]
    rw [hmin, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    exact hq _ (h2 _ (List.getElem_mem hi2))

/-! ### Pure layer: addresses -/

/-- First address of the blocks of bank `(sl, j)`. -/
def lo (G b L sl j : ℕ) : ℕ :=
  (L + 1) * G + (((sl - 1) * b + (j - 1)) * G) * (EE b * WW b)

/-- Address of the cell of gate `g`, set code `e` and state code `k` in bank `(sl, j)`. -/
def addr (G b L sl j g e k : ℕ) : ℕ := lo G b L sl j + g * (EE b * WW b) + e * WW b + k

theorem bankAddr_eq (G b L sl j g : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    (Layout.mk G b L).bankAddr sl j g X σ = addr G b L sl j g (code b X) (stc b X σ) := by
  simp only [Layout.bankAddr, Layout.block, Layout.E, Layout.W, addr, lo, EE, WW, code, stc]
  ring

theorem divmod_unique {B q r q' r' : ℕ} (hr : r < B) (hr' : r' < B)
    (h : q * B + r = q' * B + r') : q = q' ∧ r = r' := by
  have hB : 0 < B := by omega
  have e1 : (q * B + r) / B = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr, Nat.zero_add]
  have e2 : (q' * B + r') / B = q' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr', Nat.zero_add]
  have hq : q = q' := by rw [← e1, ← e2, h]
  subst hq
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem off_lt' {b e k : ℕ} (he : e < EE b) (hk : k < WW b) : e * WW b + k < EE b * WW b := by
  calc e * WW b + k < e * WW b + WW b := by omega
    _ = (e + 1) * WW b := by ring
    _ ≤ EE b * WW b := Nat.mul_le_mul_right _ he

theorem addr_inj {G b L sl j g e k g' e' k' : ℕ} (hk : k < WW b) (hk' : k' < WW b)
    (he : e < EE b) (he' : e' < EE b)
    (h : addr G b L sl j g e k = addr G b L sl j g' e' k') : g = g' ∧ e = e' ∧ k = k' := by
  unfold addr at h
  have h1 := off_lt' he hk
  have h1' := off_lt' he' hk'
  have h2 : g * (EE b * WW b) + (e * WW b + k) = g' * (EE b * WW b) + (e' * WW b + k') := by
    omega
  obtain ⟨hg, h3⟩ := divmod_unique h1 h1' h2
  obtain ⟨he, hk⟩ := divmod_unique hk hk' h3
  exact ⟨hg, he, hk⟩

theorem addr_succ (G b L sl j g e k : ℕ) :
    addr G b L sl j g e k + 1 = addr G b L sl j g e (k + 1) := rfl

theorem addr_k (G b L sl j g e k : ℕ) :
    addr G b L sl j g e k = addr G b L sl j g e 0 + k := rfl

theorem addr_e (G b L sl j g e : ℕ) :
    addr G b L sl j g (e + 1) 0 = addr G b L sl j g e 0 + WW b := by
  unfold addr; ring

theorem addr_g (G b L sl j g : ℕ) :
    addr G b L sl j (g + 1) 0 0 = addr G b L sl j g 0 0 + EE b * WW b := by
  unfold addr; ring

theorem addr_gE (G b L sl j g : ℕ) :
    addr G b L sl j g (EE b) 0 = addr G b L sl j (g + 1) 0 0 := by
  unfold addr; ring

theorem addr_zero (G b L sl j : ℕ) : addr G b L sl j 0 0 0 = lo G b L sl j := by
  unfold addr; ring

theorem addr_lt {G b L sl j g e k : ℕ} (hg : g < G) (he : e < EE b) (hk : k < WW b) :
    addr G b L sl j g e k < addr G b L sl j G 0 0 := by
  unfold addr
  have h1 := off_lt' he hk
  have h2 : (g + 1) * (EE b * WW b) ≤ G * (EE b * WW b) := Nat.mul_le_mul_right _ hg
  have h3 : (g + 1) * (EE b * WW b) = g * (EE b * WW b) + EE b * WW b := by ring
  omega

theorem addr_le_size {G b L sl j : ℕ} (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b) :
    addr G b L sl j G 0 0 ≤ (Layout.mk G b L).size := by
  obtain ⟨s', rfl⟩ : ∃ s', sl = s' + 1 := ⟨sl - 1, by omega⟩
  have h1 : s' * b + (j - 1) + 1 ≤ (s' + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (s' + 1) * b ≤ L * b := Nat.mul_le_mul_right b hslL
  have h3 : (s' * b + (j - 1) + 1) * G * (EE b * WW b) ≤ L * b * G * (EE b * WW b) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans h1 h2))
  have h4 : addr G b L (s' + 1) j G 0 0 =
      (L + 1) * G + (s' * b + (j - 1) + 1) * G * (EE b * WW b) := by
    simp only [addr, lo, Nat.add_sub_cancel]; ring
  rw [h4]
  show _ ≤ (L + 1) * G + L * b * G * ((2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128)
  exact Nat.add_le_add_left h3 _

theorem bank_ge (G b L s j g : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    (L + 1) * G ≤ (Layout.mk G b L).bankAddr s j g X σ := by
  unfold Layout.bankAddr
  exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem buf_lt {G L s g : ℕ} (b : ℕ) (hs : 1 ≤ s) (hsL : s ≤ L + 1) (hg : g < G) :
    (Layout.mk G b L).bufAddr s g < (L + 1) * G := by
  show (s - 1) * G + g < (L + 1) * G
  have h1 : (s - 1 + 1) * G ≤ (L + 1) * G := Nat.mul_le_mul_right G (by omega)
  have h2 : (s - 1 + 1) * G = (s - 1) * G + G := by ring
  omega

theorem bank_inj {G b L s j g s' j' g' : ℕ} (hb : 1 ≤ b)
    {X X' : Finset (Fin (2 ^ (b + 1) - 1))} {σ σ' : CutStates (2 ^ (b + 1) - 1) (2 ^ b)}
    (hX : InLevel j X) (hX' : InLevel j' X') (hg : g < G) (hg' : g' < G)
    (hj : 1 ≤ j) (hjb : j ≤ b) (hj' : 1 ≤ j') (hjb' : j' ≤ b) (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (h : (Layout.mk G b L).bankAddr s j g X σ = (Layout.mk G b L).bankAddr s' j' g' X' σ') :
    s = s' ∧ j = j' ∧ g = g' := by
  have o1 := off_lt' (code_lt hX) (stc_lt_WW hb hX σ)
  have o2 := off_lt' (code_lt hX') (stc_lt_WW hb hX' σ')
  have e1 : (Layout.mk G b L).bankAddr s j g X σ = (L + 1) * G +
      ((((s - 1) * b + (j - 1)) * G + g) * (EE b * WW b) + (code b X * WW b + stc b X σ)) := by
    simp only [Layout.bankAddr, Layout.block, Layout.E, Layout.W, EE, WW, code, stc]; ring
  have e2 : (Layout.mk G b L).bankAddr s' j' g' X' σ' = (L + 1) * G +
      ((((s' - 1) * b + (j' - 1)) * G + g') * (EE b * WW b) +
        (code b X' * WW b + stc b X' σ')) := by
    simp only [Layout.bankAddr, Layout.block, Layout.E, Layout.W, EE, WW, code, stc]; ring
  rw [e1, e2] at h
  obtain ⟨h1, -⟩ := divmod_unique o1 o2 (Nat.add_left_cancel h)
  obtain ⟨h2, h3⟩ := divmod_unique hg hg' h1
  obtain ⟨h4, h5⟩ := divmod_unique (show j - 1 < b by omega) (show j' - 1 < b by omega) h2
  exact ⟨by omega, by omega, h3⟩

/-! ### Pure layer: the memory read off a tape -/

theorem memOf_buf_congr (ly : Layout) (c c' : List Bool) (s : ℕ)
    (h : 1 ≤ s → s ≤ ly.L + 1 → ∀ g, g < ly.G →
      c'.getD (ly.bufAddr s g) false = c.getD (ly.bufAddr s g) false) :
    (memOf ly c').buf s = (memOf ly c).buf s := by
  refine Prod.ext ?_ rfl
  funext g
  show (if 1 ≤ s ∧ s ≤ ly.L + 1 ∧ c'.getD (ly.bufAddr s g.val) false = true then (1 : ZMod 2)
    else 0) = if 1 ≤ s ∧ s ≤ ly.L + 1 ∧ c.getD (ly.bufAddr s g.val) false = true then 1 else 0
  by_cases hs : 1 ≤ s ∧ s ≤ ly.L + 1
  · rw [h hs.1 hs.2 g.val g.isLt]
  · rw [if_neg (fun hh => hs ⟨hh.1, hh.2.1⟩), if_neg (fun hh => hs ⟨hh.1, hh.2.1⟩)]

open Classical in
theorem memOf_bank_apply (ly : Layout) (c : List Bool) (s j : ℕ) (g : Fin ly.G)
    (X : Finset (Fin (2 ^ (ly.b + 1) - 1))) (σ : CutStates (2 ^ (ly.b + 1) - 1) (2 ^ ly.b)) :
    ((memOf ly c).bank s j).2 g X σ =
      if 1 ≤ s ∧ s ≤ ly.L ∧ 1 ≤ j ∧ j ≤ ly.b ∧ InLevel j X ∧
        c.getD (ly.bankAddr s j g.val X σ) false = true then 1 else 0 := rfl

theorem memOf_bank_congr (ly : Layout) (c c' : List Bool) (s j : ℕ)
    (h : 1 ≤ s → s ≤ ly.L → 1 ≤ j → j ≤ ly.b → ∀ g, g < ly.G → ∀ X σ, InLevel j X →
      c'.getD (ly.bankAddr s j g X σ) false = c.getD (ly.bankAddr s j g X σ) false) :
    (memOf ly c').bank s j = (memOf ly c).bank s j := by
  refine Prod.ext rfl ?_
  funext g X σ
  rw [memOf_bank_apply, memOf_bank_apply]
  by_cases hc : 1 ≤ s ∧ s ≤ ly.L ∧ 1 ≤ j ∧ j ≤ ly.b ∧ InLevel j X
  · rw [h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 g.val g.isLt X σ hc.2.2.2.2]
  · rw [if_neg (fun hh => hc ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩),
      if_neg (fun hh => hc ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩)]

/-- The bit computed by the level-bit child for the tape `cat`. -/
noncomputable def lvBit (I : Instance) (b L : ℕ) (cat : List Bool) (sl j g : ℕ) (mode : Bool)
    (X : Finset (Fin (2 ^ (b + 1) - 1))) (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) : Bool :=
  if hg : g < I.gates.length then
    decide (levelOp (wordMatrix I.gates I.input b g) (ordAlg b) j
      (((memOf (Layout.mk I.gates.length b L) cat).bank sl (j - 1)).2 ⟨g, hg⟩)
      (if mode then ((memOf (Layout.mk I.gates.length b L) cat).buf sl).1 else 0) X σ = 1)
  else false

/-- The bit to xor into the cell of `(g, X, σ)`. -/
noncomputable def betaBit (I : Instance) (b L : ℕ) (cat : List Bool) (sl j : ℕ) (post : Bool)
    (g : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    Bool :=
  xor (lvBit I b L cat sl j g true X σ) (if post then false else lvBit I b L cat sl j g false X σ)

theorem betaBit_congr (I : Instance) (b L : ℕ) (c c0 : List Bool) (sl j : ℕ) (post : Bool)
    (g : ℕ) (X : Finset (Fin (2 ^ (b + 1) - 1))) (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b))
    (h1 : (memOf (Layout.mk I.gates.length b L) c).bank sl (j - 1) =
      (memOf (Layout.mk I.gates.length b L) c0).bank sl (j - 1))
    (h2 : (memOf (Layout.mk I.gates.length b L) c).buf sl =
      (memOf (Layout.mk I.gates.length b L) c0).buf sl) :
    betaBit I b L c sl j post g X σ = betaBit I b L c0 sl j post g X σ := by
  unfold betaBit lvBit
  rw [h1, h2]

/-! ### Pure layer: the tape invariant -/

/-- Cell `a` of `c` has received its target bit (relative to `c0`). -/
def Good (c0 c : List Bool) (T : ℕ → Bool → Prop) (a : ℕ) : Prop :=
  (∀ β, T a β → c.getD a false = xor (c0.getD a false) β) ∧
  ((¬ ∃ β, T a β) → c.getD a false = c0.getD a false)

/-- All cells below `p` are done, all cells from `p` on are untouched. -/
def Inv (c0 c : List Bool) (T : ℕ → Bool → Prop) (p : ℕ) : Prop :=
  ∀ a, (a < p → Good c0 c T a) ∧ (p ≤ a → c.getD a false = c0.getD a false)

theorem inv_zero (c0 : List Bool) (T : ℕ → Bool → Prop) : Inv c0 c0 T 0 :=
  fun a => ⟨fun h => absurd h (Nat.not_lt_zero a), fun _ => rfl⟩

theorem inv_same {c0 c : List Bool} {T : ℕ → Bool → Prop} {p : ℕ} (h : Inv c0 c T p) :
    ∀ a, (¬ ∃ β, T a β) → c.getD a false = c0.getD a false := by
  intro a ha
  rcases Nat.lt_or_ge a p with h1 | h1
  · exact ((h a).1 h1).2 ha
  · exact (h a).2 h1

theorem inv_jump {c0 c : List Bool} {T : ℕ → Bool → Prop} {p p' : ℕ} (h : Inv c0 c T p)
    (hpp : p ≤ p') (hT : ∀ a, p ≤ a → a < p' → ¬ ∃ β, T a β) : Inv c0 c T p' := by
  intro a
  refine ⟨fun ha => ?_, fun ha => (h a).2 (le_trans hpp ha)⟩
  rcases Nat.lt_or_ge a p with h1 | h1
  · exact (h a).1 h1
  · exact ⟨fun β hβ => absurd ⟨β, hβ⟩ (hT a h1 ha), fun _ => (h a).2 h1⟩

theorem inv_step {c0 c : List Bool} {T : ℕ → Bool → Prop} {p : ℕ} (β' : Bool)
    (h : Inv c0 c T p) (hp : p < c.length) (hu : ∀ β, T p β → β = β') (hex : ∃ β, T p β) :
    Inv c0 (c.set p (xor (c.getD p false) β')) T (p + 1) := by
  intro a
  by_cases hap : a = p
  · subst hap
    have hg : (c.set a (xor (c.getD a false) β')).getD a false = xor (c0.getD a false) β' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hp, Option.getD_some,
        (h a).2 le_rfl]
    exact ⟨fun _ => ⟨fun β hβ => by rw [hg, hu β hβ], fun hn => absurd hex hn⟩,
      fun hh => absurd hh (by omega)⟩
  · have hg : (c.set p (xor (c.getD p false) β')).getD a false = c.getD a false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun e => hap e.symm),
        ← List.getD_eq_getElem?_getD]
    refine ⟨fun ha => ?_, fun ha => by rw [hg]; exact (h a).2 (by omega)⟩
    have h' := (h a).1 (by omega)
    exact ⟨fun β hβ => by rw [hg]; exact h'.1 β hβ, fun hn => by rw [hg]; exact h'.2 hn⟩

theorem inv_all {c0 c : List Bool} {T : ℕ → Bool → Prop} {p : ℕ} (h : Inv c0 c T p)
    (hlt : ∀ a β, T a β → a < p) : ∀ a, Good c0 c T a := by
  intro a
  rcases Nat.lt_or_ge a p with h1 | h1
  · exact (h a).1 h1
  · exact ⟨fun β hβ => absurd (hlt a β hβ) (by omega), fun _ => (h a).2 h1⟩

/-- Targets of an interior level. -/
def TInt (I : Instance) (b L : ℕ) (c0 : List Bool) (sl j : ℕ) (post : Bool) (a : ℕ)
    (β : Bool) : Prop :=
  ∃ g X σ, g < I.gates.length ∧ InLevel j X ∧
    a = addr I.gates.length b L sl j g (code b X) (stc b X σ) ∧
    β = betaBit I b L c0 sl j post g X σ

/-- Targets of the top level. -/
def TTop (I : Instance) (b L : ℕ) (c0 : List Bool) (sl : ℕ) (post : Bool) (a : ℕ)
    (β : Bool) : Prop :=
  ∃ g, g < I.gates.length ∧ a = sl * I.gates.length + g ∧
    β = betaBit I b L c0 sl (b + 1) post g Finset.univ (readoutStates b)

theorem TInt_at {I : Instance} {b L : ℕ} {c0 : List Bool} {sl j : ℕ} {post : Bool}
    {g e k : ℕ} {β : Bool} (hb : 1 ≤ b) (he : e < EE b) (hk : k < WW b)
    (h : TInt I b L c0 sl j post (addr I.gates.length b L sl j g e k) β) :
    ∃ X σ, InLevel j X ∧ code b X = e ∧ stc b X σ = k ∧ β = betaBit I b L c0 sl j post g X σ := by
  obtain ⟨g', X, σ, -, hX, he', hβ⟩ := h
  obtain ⟨h1, h2, h3⟩ := addr_inj hk (stc_lt_WW hb hX σ) he (code_lt hX) he'
  subst h1
  exact ⟨X, σ, hX, h2.symm, h3.symm, hβ⟩

theorem TInt_lt {I : Instance} {b L : ℕ} {c0 : List Bool} {sl j : ℕ} {post : Bool}
    {a : ℕ} {β : Bool} (hb : 1 ≤ b) (h : TInt I b L c0 sl j post a β) :
    a < addr I.gates.length b L sl j I.gates.length 0 0 := by
  obtain ⟨g, X, σ, hg, hX, rfl, -⟩ := h
  exact addr_lt hg (code_lt hX) (stc_lt_WW hb hX σ)

theorem TInt_ge {I : Instance} {b L : ℕ} {c0 : List Bool} {sl j : ℕ} {post : Bool}
    {a : ℕ} {β : Bool} (h : TInt I b L c0 sl j post a β) :
    addr I.gates.length b L sl j 0 0 0 ≤ a := by
  obtain ⟨g, X, σ, hg, hX, rfl, -⟩ := h
  unfold addr
  have : 0 * (EE b * WW b) = 0 := Nat.zero_mul _
  have : 0 * WW b = 0 := Nat.zero_mul _
  omega

theorem stable_int {I : Instance} {b L : ℕ} {c0 c : List Bool} {sl j : ℕ} {post : Bool}
    (hb : 1 ≤ b) (hsl : 1 ≤ sl) (hj : 1 ≤ j) (hjb : j ≤ b)
    (hS : ∀ a, (¬ ∃ β, TInt I b L c0 sl j post a β) → c.getD a false = c0.getD a false) :
    (memOf (Layout.mk I.gates.length b L) c).bank sl (j - 1) =
      (memOf (Layout.mk I.gates.length b L) c0).bank sl (j - 1) ∧
    (memOf (Layout.mk I.gates.length b L) c).buf sl =
      (memOf (Layout.mk I.gates.length b L) c0).buf sl := by
  constructor
  · refine memOf_bank_congr _ c0 c sl (j - 1) (fun h1 _ h3 h4 g hg X σ hX => hS _ ?_)
    rintro ⟨β, g', X', σ', hg', hX', he, -⟩
    rw [← bankAddr_eq] at he
    have := bank_inj hb hX hX' hg hg' h3 h4 hj hjb h1 hsl he
    omega
  · refine memOf_buf_congr _ c0 c sl (fun h1 h2 g hg => hS _ ?_)
    rintro ⟨β, g', X', σ', -, -, he, -⟩
    rw [← bankAddr_eq] at he
    have h3 := buf_lt b h1 h2 hg
    have h4 := bank_ge I.gates.length b L sl j g' X' σ'
    change (Layout.mk I.gates.length b L).bufAddr sl g < (L + 1) * I.gates.length at h3
    omega

theorem stable_top {I : Instance} {b L : ℕ} {c0 c : List Bool} {sl : ℕ} {post : Bool}
    (hsl : 1 ≤ sl) (hslL : sl ≤ L)
    (hS : ∀ a, (¬ ∃ β, TTop I b L c0 sl post a β) → c.getD a false = c0.getD a false) :
    (memOf (Layout.mk I.gates.length b L) c).bank sl (b + 1 - 1) =
      (memOf (Layout.mk I.gates.length b L) c0).bank sl (b + 1 - 1) ∧
    (memOf (Layout.mk I.gates.length b L) c).buf sl =
      (memOf (Layout.mk I.gates.length b L) c0).buf sl := by
  have hG : sl * I.gates.length + I.gates.length ≤ (L + 1) * I.gates.length := by
    have h1 : (sl + 1) * I.gates.length ≤ (L + 1) * I.gates.length :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (sl + 1) * I.gates.length = sl * I.gates.length + I.gates.length := by ring
    omega
  constructor
  · refine memOf_bank_congr _ c0 c sl (b + 1 - 1) (fun _ _ _ _ g hg X σ hX => hS _ ?_)
    rintro ⟨β, g', hg', he, -⟩
    have h4 := bank_ge I.gates.length b L sl (b + 1 - 1) g X σ
    omega
  · refine memOf_buf_congr _ c0 c sl (fun h1 h2 g hg => hS _ ?_)
    rintro ⟨β, g', hg', he, -⟩
    change (sl - 1) * I.gates.length + g = sl * I.gates.length + g' at he
    have h5 : (sl - 1 + 1) * I.gates.length = (sl - 1) * I.gates.length + I.gates.length := by
      ring
    rw [Nat.sub_add_cancel hsl] at h5
    have hg2 : g < I.gates.length := hg
    omega

/-! ### Pure layer: from the tape to `PrimPost` -/

theorem zmod_pre : ∀ (o : Bool) (z1 z0 : ZMod 2),
    (if xor o (xor (decide (z1 = 1)) (decide (z0 = 1))) = true then (1 : ZMod 2) else 0) =
      (if o = true then 1 else 0) + (z0 + z1) := by decide

theorem zmod_post : ∀ (o : Bool) (z1 : ZMod 2),
    (if xor o (xor (decide (z1 = 1)) false) = true then (1 : ZMod 2) else 0) =
      (if o = true then 1 else 0) + z1 := by decide

theorem bank_ite {s L j b : ℕ} {Q : Prop} (t : Bool) (h : 1 ≤ s ∧ s ≤ L ∧ 1 ≤ j ∧ j ≤ b ∧ Q)
    {inst : Decidable (1 ≤ s ∧ s ≤ L ∧ 1 ≤ j ∧ j ≤ b ∧ Q ∧ t = true)} :
    @ite _ (1 ≤ s ∧ s ≤ L ∧ 1 ≤ j ∧ j ≤ b ∧ Q ∧ t = true) inst (1 : ZMod 2) 0 =
      if t = true then 1 else 0 := by
  cases t
  · rw [if_neg (fun hh => absurd hh.2.2.2.2.2 (by simp)), if_neg (by simp)]
  · rw [if_pos ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩, if_pos rfl]

theorem bank_ite_neg {s L j b : ℕ} {Q : Prop} (t : Bool)
    (h : ¬ (1 ≤ s ∧ s ≤ L ∧ 1 ≤ j ∧ j ≤ b ∧ Q))
    {inst : Decidable (1 ≤ s ∧ s ≤ L ∧ 1 ≤ j ∧ j ≤ b ∧ Q ∧ t = true)} :
    @ite _ (1 ≤ s ∧ s ≤ L ∧ 1 ≤ j ∧ j ≤ b ∧ Q ∧ t = true) inst (1 : ZMod 2) 0 = 0 :=
  if_neg (fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩)

theorem buf_ite {s L : ℕ} (t : Bool) (h : 1 ≤ s ∧ s ≤ L + 1)
    {inst : Decidable (1 ≤ s ∧ s ≤ L + 1 ∧ t = true)} :
    @ite _ (1 ≤ s ∧ s ≤ L + 1 ∧ t = true) inst (1 : ZMod 2) 0 = if t = true then 1 else 0 := by
  cases t
  · rw [if_neg (fun hh => absurd hh.2.2 (by simp)), if_neg (by simp)]
  · rw [if_pos ⟨h.1, h.2, rfl⟩, if_pos rfl]

theorem applyPrim_int {U : Type*} [AddCommGroup U] (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U)
    (sl j : ℕ) (post : Bool) (m : SlabMem U) (hj : j ≠ d) (hj1 : j - 1 ≠ d) :
    (applyPrim d A h0 (if post then .post sl j else .pre sl j) m).buf = m.buf ∧
    (applyPrim d A h0 (if post then .post sl j else .pre sl j) m).bank =
      Function.update m.bank sl (Function.update (m.bank sl) j (m.bank sl j +
        (if post then A sl j (m.bank sl (j - 1)) (m.buf sl)
          else A sl j (m.bank sl (j - 1)) 0 + A sl j (m.bank sl (j - 1)) (m.buf sl)))) := by
  cases post <;> simp [applyPrim, SlabMem.addBank, SlabMem.readBank, hj, hj1]

theorem applyPrim_top {U : Type*} [AddCommGroup U] (d : ℕ) (A : ℕ → ℕ → U → U → U) (h0 : U)
    (sl : ℕ) (post : Bool) (m : SlabMem U) (hd : d - 1 ≠ d) :
    (applyPrim d A h0 (if post then .post sl d else .pre sl d) m).bank = m.bank ∧
    (applyPrim d A h0 (if post then .post sl d else .pre sl d) m).buf =
      Function.update m.buf (sl + 1) (m.buf (sl + 1) +
        (if post then A sl d (m.bank sl (d - 1)) (m.buf sl)
          else A sl d (m.bank sl (d - 1)) 0 + A sl d (m.bank sl (d - 1)) (m.buf sl))) := by
  cases post <;> simp [applyPrim, SlabMem.addBank, SlabMem.readBank, hd]

theorem lvBit_eq (I : Instance) (b L : ℕ) (c : List Bool) (sl j : ℕ) (hjne : j ≠ b + 1)
    (g : Fin I.gates.length) (X : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) :
    lvBit I b L c sl j g.val true X σ = decide ((algOp I.gates I.input b (ordAlg b) j
      ((memOf (Layout.mk I.gates.length b L) c).bank sl (j - 1))
      ((memOf (Layout.mk I.gates.length b L) c).buf sl)).2 g X σ = 1) ∧
    lvBit I b L c sl j g.val false X σ = decide ((algOp I.gates I.input b (ordAlg b) j
      ((memOf (Layout.mk I.gates.length b L) c).bank sl (j - 1)) 0).2 g X σ = 1) := by
  unfold lvBit algOp
  rw [dif_pos g.isLt, dif_pos g.isLt, if_neg hjne, if_neg hjne]
  exact ⟨rfl, rfl⟩

theorem lvBit_eq_top (I : Instance) (b L : ℕ) (c : List Bool) (sl : ℕ)
    (g : Fin I.gates.length) :
    lvBit I b L c sl (b + 1) g.val true Finset.univ (readoutStates b) =
      decide ((algOp I.gates I.input b (ordAlg b) (b + 1)
        ((memOf (Layout.mk I.gates.length b L) c).bank sl (b + 1 - 1))
        ((memOf (Layout.mk I.gates.length b L) c).buf sl)).1 g = 1) ∧
    lvBit I b L c sl (b + 1) g.val false Finset.univ (readoutStates b) =
      decide ((algOp I.gates I.input b (ordAlg b) (b + 1)
        ((memOf (Layout.mk I.gates.length b L) c).bank sl (b + 1 - 1)) 0).1 g = 1) := by
  unfold lvBit algOp
  rw [dif_pos g.isLt, dif_pos g.isLt, if_pos (rfl : b + 1 = b + 1),
    if_pos (rfl : b + 1 = b + 1)]
  exact ⟨rfl, rfl⟩

theorem tape_post_int (I : Instance) (b L : ℕ) (hb : 1 ≤ b) (sl j : ℕ) (post : Bool)
    (c c' : List Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b)
    (hG : ∀ a, Good c c' (TInt I b L c sl j post) a) :
    (memOf (Layout.mk I.gates.length b L) c').buf =
      (applyPrim (b + 1) (fun _ => algOp I.gates I.input b (ordAlg b))
        (roundVec I.gates I.input 0, 0) (if post then .post sl j else .pre sl j)
        (memOf (Layout.mk I.gates.length b L) c)).buf ∧
    (memOf (Layout.mk I.gates.length b L) c').bank =
      (applyPrim (b + 1) (fun _ => algOp I.gates I.input b (ordAlg b))
        (roundVec I.gates I.input 0, 0) (if post then .post sl j else .pre sl j)
        (memOf (Layout.mk I.gates.length b L) c)).bank ∧
    (∀ a, ¬ (Layout.mk I.gates.length b L).Used a → c'.getD a false = c.getD a false) := by
  have hjne : j ≠ b + 1 := by omega
  have hj1ne : j - 1 ≠ b + 1 := by omega
  have hT : ∀ g X σ, g < I.gates.length → InLevel j X →
      c'.getD ((Layout.mk I.gates.length b L).bankAddr sl j g X σ) false =
        xor (c.getD ((Layout.mk I.gates.length b L).bankAddr sl j g X σ) false)
          (betaBit I b L c sl j post g X σ) :=
    fun g X σ hg hX => (hG _).1 _ ⟨g, X, σ, hg, hX, bankAddr_eq _ _ _ _ _ _ _ _, rfl⟩
  have hN : ∀ a, (¬ ∃ g X σ, g < I.gates.length ∧ InLevel j X ∧
      a = (Layout.mk I.gates.length b L).bankAddr sl j g X σ) →
      c'.getD a false = c.getD a false := fun a ha => (hG a).2 (by
    rintro ⟨β, g, X, σ, hg, hX, he, -⟩
    exact ha ⟨g, X, σ, hg, hX, by rw [bankAddr_eq]; exact he⟩)
  obtain ⟨hRbuf, hRbank⟩ := applyPrim_int (b + 1)
    (fun _ => algOp I.gates I.input b (ordAlg b)) (roundVec I.gates I.input 0, 0) sl j post
    (memOf (Layout.mk I.gates.length b L) c) hjne hj1ne
  refine ⟨?_, ?_, ?_⟩
  · rw [hRbuf]
    funext s
    refine memOf_buf_congr _ c c' s (fun h1 h2 g hg => hN _ ?_)
    rintro ⟨g', X, σ, -, -, he⟩
    have h3 := buf_lt b h1 h2 hg
    have h4 := bank_ge I.gates.length b L sl j g' X σ
    change (Layout.mk I.gates.length b L).bufAddr s g < (L + 1) * I.gates.length at h3
    omega
  · rw [hRbank]
    funext s' j'
    by_cases hsj : s' = sl ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hsj
      rw [Function.update_self, Function.update_self]
      refine Prod.ext ?_ ?_
      · cases post <;> simp [memOf, algOp, hjne]
      · funext g X σ
        rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, memOf_bank_apply,
          memOf_bank_apply]
        by_cases hX : InLevel j' X
        · have hc : 1 ≤ s' ∧ s' ≤ L ∧ 1 ≤ j' ∧ j' ≤ b ∧ InLevel j' X :=
            ⟨hsl, hslL, hj, hjb, hX⟩
          rw [hT g.val X σ g.isLt hX, bank_ite _ hc, bank_ite _ hc]
          obtain ⟨hl1, hl0⟩ := lvBit_eq I b L c s' j' hjne g X σ
          cases post
          · unfold betaBit
            rw [hl1, hl0]
            simp only [Bool.false_eq_true, if_false, Prod.snd_add, Pi.add_apply]
            exact zmod_pre _ _ _
          · unfold betaBit
            rw [hl1]
            simp only [if_true]
            exact zmod_post _ _
        · have hc : ¬ (1 ≤ s' ∧ s' ≤ L ∧ 1 ≤ j' ∧ j' ≤ b ∧ InLevel j' X) :=
            fun h => hX h.2.2.2.2
          rw [bank_ite_neg _ hc, bank_ite_neg _ hc]
          have hz : ∀ Y v, (algOp I.gates I.input b (ordAlg b) j' Y v).2 g X σ = 0 := by
            intro Y v
            unfold algOp levelOp
            rw [if_neg hjne]
            simp [hX]
          cases post <;> simp [hz]
    · have hu : Function.update (memOf (Layout.mk I.gates.length b L) c).bank sl
          (Function.update ((memOf (Layout.mk I.gates.length b L) c).bank sl) j
            ((memOf (Layout.mk I.gates.length b L) c).bank sl j +
              (if post then algOp I.gates I.input b (ordAlg b) j
                  ((memOf (Layout.mk I.gates.length b L) c).bank sl (j - 1))
                  ((memOf (Layout.mk I.gates.length b L) c).buf sl)
                else algOp I.gates I.input b (ordAlg b) j
                  ((memOf (Layout.mk I.gates.length b L) c).bank sl (j - 1)) 0 +
                  algOp I.gates I.input b (ordAlg b) j
                  ((memOf (Layout.mk I.gates.length b L) c).bank sl (j - 1))
                  ((memOf (Layout.mk I.gates.length b L) c).buf sl)))) s' j' =
          (memOf (Layout.mk I.gates.length b L) c).bank s' j' := by
        by_cases hs : s' = sl
        · subst hs
          rw [Function.update_self, Function.update_of_ne (fun h => hsj ⟨rfl, h⟩)]
        · rw [Function.update_of_ne hs]
      rw [hu]
      refine memOf_bank_congr _ c c' s' j' (fun h1 _ h3 h4 g hg X σ hX => hN _ ?_)
      rintro ⟨g', X', σ', hg', hX', he⟩
      have := bank_inj hb hX hX' hg hg' h3 h4 hj hjb h1 hsl he
      exact hsj ⟨this.1, this.2.1⟩
  · intro a ha
    apply hN
    rintro ⟨g, X, σ, hg, hX, rfl⟩
    exact ha (Or.inr ⟨sl, j, g, X, σ, hsl, hslL, hj, hjb, hg, hX, rfl⟩)

theorem tape_post_top (I : Instance) (b L : ℕ) (sl : ℕ) (post : Bool)
    (c c' : List Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L)
    (hG : ∀ a, Good c c' (TTop I b L c sl post) a) :
    (memOf (Layout.mk I.gates.length b L) c').buf =
      (applyPrim (b + 1) (fun _ => algOp I.gates I.input b (ordAlg b))
        (roundVec I.gates I.input 0, 0) (if post then .post sl (b + 1) else .pre sl (b + 1))
        (memOf (Layout.mk I.gates.length b L) c)).buf ∧
    (memOf (Layout.mk I.gates.length b L) c').bank =
      (applyPrim (b + 1) (fun _ => algOp I.gates I.input b (ordAlg b))
        (roundVec I.gates I.input 0, 0) (if post then .post sl (b + 1) else .pre sl (b + 1))
        (memOf (Layout.mk I.gates.length b L) c)).bank ∧
    (∀ a, ¬ (Layout.mk I.gates.length b L).Used a → c'.getD a false = c.getD a false) := by
  have hT : ∀ g, g < I.gates.length → c'.getD (sl * I.gates.length + g) false =
      xor (c.getD (sl * I.gates.length + g) false)
        (betaBit I b L c sl (b + 1) post g Finset.univ (readoutStates b)) :=
    fun g hg => (hG _).1 _ ⟨g, hg, rfl, rfl⟩
  have hN : ∀ a, (¬ ∃ g, g < I.gates.length ∧ a = sl * I.gates.length + g) →
      c'.getD a false = c.getD a false := fun a ha => (hG a).2 (by
    rintro ⟨β, g, hg, he, -⟩
    exact ha ⟨g, hg, he⟩)
  have hGL : sl * I.gates.length + I.gates.length ≤ (L + 1) * I.gates.length := by
    have h1 : (sl + 1) * I.gates.length ≤ (L + 1) * I.gates.length :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (sl + 1) * I.gates.length = sl * I.gates.length + I.gates.length := by ring
    omega
  obtain ⟨hRbank, hRbuf⟩ := applyPrim_top (b + 1)
    (fun _ => algOp I.gates I.input b (ordAlg b)) (roundVec I.gates I.input 0, 0) sl post
    (memOf (Layout.mk I.gates.length b L) c) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hRbuf]
    funext s'
    by_cases hs : s' = sl + 1
    · subst hs
      rw [Function.update_self]
      refine Prod.ext ?_ ?_
      · funext g
        rw [Prod.fst_add, Pi.add_apply]
        show (if 1 ≤ sl + 1 ∧ sl + 1 ≤ L + 1 ∧
            c'.getD ((sl + 1 - 1) * I.gates.length + g.val) false = true then (1 : ZMod 2)
            else 0) =
          (if 1 ≤ sl + 1 ∧ sl + 1 ≤ L + 1 ∧
            c.getD ((sl + 1 - 1) * I.gates.length + g.val) false = true then (1 : ZMod 2)
            else 0) + _
        have hc : 1 ≤ sl + 1 ∧ sl + 1 ≤ L + 1 := ⟨by omega, by omega⟩
        rw [Nat.add_sub_cancel, hT g.val g.isLt, buf_ite _ hc, buf_ite _ hc]
        obtain ⟨hl1, hl0⟩ := lvBit_eq_top I b L c sl g
        cases post
        · unfold betaBit
          rw [hl1, hl0]
          simp only [Bool.false_eq_true, if_false, Prod.fst_add, Pi.add_apply]
          exact zmod_pre _ _ _
        · unfold betaBit
          rw [hl1]
          simp only [if_true]
          exact zmod_post _ _
      · cases post <;> simp [memOf, algOp]
    · rw [Function.update_of_ne hs]
      refine memOf_buf_congr _ c c' s' (fun h1 h2 g hg => hN _ ?_)
      rintro ⟨g', hg', he⟩
      change (s' - 1) * I.gates.length + g = sl * I.gates.length + g' at he
      obtain ⟨h3, -⟩ := divmod_unique hg hg' he
      omega
  · rw [hRbank]
    funext s' j'
    refine memOf_bank_congr _ c c' s' j' (fun _ _ _ _ g hg X σ hX => hN _ ?_)
    rintro ⟨g', hg', he⟩
    have := bank_ge I.gates.length b L s' j' g X σ
    omega
  · intro a ha
    apply hN
    rintro ⟨g, hg, rfl⟩
    exact ha (Or.inl ⟨sl + 1, g, by omega, Nat.succ_le_succ hslL, hg, by simp [Layout.bufAddr]⟩)

/-! ### Pure layer: the top-level set and its readout states -/

theorem endCuts_univ (m : ℕ) (hm : 1 ≤ m) :
    endCuts (Finset.univ : Finset (Fin m)) = [0, m] := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (endCuts_sorted _) (by simp; omega)
    (fun c => ?_)
  rw [endCuts_eq_filter, List.mem_filter, List.mem_range]
  have h1 : (c ∈ (Finset.univ : Finset (Fin m)).image fun x => x.val + 1) ↔ 1 ≤ c ∧ c ≤ m := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      have := x.isLt
      omega
    · intro h
      exact ⟨⟨c - 1, by omega⟩, by simp; omega⟩
  have h2 : (c ∈ (Finset.univ : Finset (Fin m)).image fun x => x.val) ↔ c < m := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.isLt
    · intro h
      exact ⟨⟨c, h⟩, rfl⟩
  simp only [bne_iff_ne, ne_eq, decide_eq_decide, h1, h2, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨h3, h4⟩
    by_contra h5
    exact h4 ⟨fun _ => by omega, fun _ => by omega⟩
  · rintro (rfl | rfl)
    · exact ⟨by omega, fun h => by omega⟩
    · exact ⟨by omega, fun h => by omega⟩

theorem wp_pos (b : ℕ) : 1 ≤ 2 ^ (b + 1) - 1 := by
  have h : 1 < 2 ^ (b + 1) := Nat.one_lt_two_pow (by omega)
  omega

theorem inLevel_univ (b : ℕ) :
    InLevel (b + 1) (Finset.univ : Finset (Fin (2 ^ (b + 1) - 1))) := by
  refine ⟨by simp, ⟨fun i => if i.val = 0 then (0, 2 ^ (b + 1) - 1) else (0, 0), ?_⟩⟩
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨0, by norm_num⟩, by simp⟩
  · rintro ⟨i, hi⟩
    split_ifs at hi with h0
    · exact ⟨⟨a, hi.2⟩, rfl⟩
    · exact absurd hi.2 (by simp)

theorem code_univ (b : ℕ) :
    code b Finset.univ = (2 ^ (b + 1) - 1) * 2 ^ (b + 1) := by
  unfold code
  rw [endCuts_univ _ (wp_pos b)]
  simp [Nat.ofDigits_cons]
  ring

theorem stc_univ (b : ℕ) (hb : 1 ≤ b) :
    stc b Finset.univ (readoutStates b) = 2 ^ b := by
  have hw := wp_pos b
  obtain ⟨-, -, -, h0, h1⟩ := stateNum_facts b
  unfold stc
  rw [endCuts_univ _ hw]
  have e0 : readoutStates b ⟨min 0 (2 ^ (b + 1) - 1), by omega⟩ =
      stateEquiv b (fun _ => false) := by
    unfold readoutStates
    rw [if_neg]
    intro h
    have h' := congrArg Fin.val h
    simp at h'
    omega
  have e1 : readoutStates b ⟨min (2 ^ (b + 1) - 1) (2 ^ (b + 1) - 1), by omega⟩ =
      stateEquiv b (fun k => decide (k.val = 0)) := by
    unfold readoutStates
    rw [if_pos]
    apply Fin.ext
    simp
  simp only [List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, e0, e1, h0,
    h1 hb]
  simp

variable {x : List Bool} {w : ℕ}

/-! ### Pure layer: positions inside the input -/

/-- The list `u` occurs in `x` at offset `a`. -/
def At (x : List Bool) (a : ℕ) (u : List Bool) : Prop := ∀ j, j < u.length → x[a + j]? = u[j]?

theorem At.lt {x u : List Bool} {a j : ℕ} (h : At x a u) (hj : j < u.length) :
    a + j < x.length := by
  by_contra hge
  have h1 := h j hj
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hj] at h1
  exact absurd h1 (by simp)

theorem At.bit {x u : List Bool} {a j : ℕ} (h : At x a u) (hj : j < u.length) :
    inBit x (a + j + 1) = u.getD j false := by
  unfold inBit
  rw [if_neg (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, h j hj]

theorem At.left {x u v : List Bool} {a : ℕ} (h : At x a (u ++ v)) : At x a u := fun j hj => by
  rw [h j (by rw [List.length_append]; omega), List.getElem?_append_left hj]

theorem At.right {x u v : List Bool} {a : ℕ} (h : At x a (u ++ v)) :
    At x (a + u.length) v := fun j hj => by
  have h1 := h (u.length + j) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h1
  rw [Nat.add_assoc]; exact h1

theorem At.trans {x u v : List Bool} {a b : ℕ} (h1 : At x a u) (h2 : At u b v) :
    At x (a + b) v := fun j hj => by
  have hb := h2.lt hj
  rw [Nat.add_assoc, h1 (b + j) hb, h2 j hj]

theorem At.cast {x u : List Bool} {a a' : ℕ} (h : At x a u) (e : a = a') : At x a' u := e ▸ h

theorem at_self_append (l u : List Bool) : At (l ++ u) l.length u := fun j _ => by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem unary_length (k : ℕ) : (unary k).length = k + 1 := by simp [unary]

theorem unary_getD_lt {j k : ℕ} (h : j < k) : (unary k).getD j false = true := by
  unfold unary
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem unary_getD_self (k : ℕ) : (unary k).getD k false = false := by
  unfold unary
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

theorem At.one {x : List Bool} {a k j : ℕ} (h : At x a (unary k)) (hj : j < k) :
    inBit x (a + j + 1) = true := by
  rw [h.bit (by rw [unary_length]; omega), unary_getD_lt hj]

theorem At.zero {x : List Bool} {a k : ℕ} (h : At x a (unary k)) :
    inBit x (a + k + 1) = false := by
  rw [h.bit (by rw [unary_length]; omega), unary_getD_self]

theorem At.ulen {x : List Bool} {a k : ℕ} (h : At x a (unary k)) : a + k < x.length :=
  h.lt (by rw [unary_length]; omega)

theorem shape2 (pre : List Bool) (I : Instance) :
    At (pre ++ I.encode) pre.length (unary I.depthBound) ∧
    At (pre ++ I.encode) (pre.length + I.depthBound + 1) (unary I.gates.length) := by
  have h0 : At (pre ++ I.encode) pre.length
      (unary I.depthBound ++ unary I.gates.length ++ I.gates.flatMap Gate.encode ++
        unary I.input.length ++ I.input ++ unary I.output) := at_self_append _ _
  exact ⟨h0.left.left.left.left.left,
    h0.left.left.left.left.right.cast (by rw [unary_length]; omega)⟩

/-! ### Time arithmetic (unary counting, layout size) -/

/-- Bound for counting one unary field. -/
def cU (N : ℕ) : ℕ := N * (6 * N + 3)

theorem cnt_time (N j : ℕ) : (6 * N + 1) + (j + 1) * (6 * N + 2 + 1) ≤ (j + 2) * (6 * N + 3) := by
  nlinarith [Nat.zero_le (N * j)]

theorem size_le (G b L n : ℕ) (hn : 2 ≤ n) (hG : G ≤ n) :
    (Layout.mk G b L).size ≤ (L + 1) * n ^ 300 * 2 ^ (300 * b) := by
  simp only [Layout.size, Layout.block, Layout.E, Layout.W]
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have h1 : (2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128 = 2 ^ 128 * 2 ^ (256 * b) := by ring
  have h2 : (2 : ℕ) ^ 128 ≤ n ^ 128 := Nat.pow_le_pow_left hn 128
  have h3 : 2 ^ (300 * b) = 2 ^ b * 2 ^ (256 * b) * 2 ^ (43 * b) := by ring
  have h4 : n ^ 300 = n * n ^ 128 * n ^ 170 * n := by ring
  have hA : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hC : 1 ≤ 2 ^ (256 * b) := Nat.one_le_two_pow
  have hD : 1 ≤ 2 ^ (43 * b) := Nat.one_le_two_pow
  have hP : 1 ≤ n ^ 128 := Nat.one_le_pow _ _ (by omega)
  have hQ : 1 ≤ n ^ 170 := Nat.one_le_pow _ _ (by omega)
  rw [h1, h3, h4]
  generalize 2 ^ b = A at *
  generalize 2 ^ (256 * b) = C at *
  generalize 2 ^ (43 * b) = D at *
  generalize n ^ 128 = P at *
  generalize n ^ 170 = Q at *
  generalize (2 : ℕ) ^ 128 = T at *
  have hX : 1 ≤ A * P * C := Nat.mul_pos (Nat.mul_pos hA hP) hC
  have hQD : 2 ≤ Q * D * n := by
    calc 2 ≤ n := hn
      _ = 1 * n := (Nat.one_mul n).symm
      _ ≤ Q * D * n := Nat.mul_le_mul (Nat.mul_pos hQ hD) le_rfl
  calc (L + 1) * G + L * b * G * (T * C)
      ≤ (L + 1) * n + (L + 1) * A * n * (P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hG)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ L) hb) hG)
            (Nat.mul_le_mul h2 le_rfl))
    _ = (L + 1) * n * 1 + (L + 1) * n * (A * P * C) := by ring
    _ ≤ (L + 1) * n * (A * P * C) + (L + 1) * n * (A * P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hX) le_rfl
    _ = (L + 1) * n * (A * P * C) * 2 := by ring
    _ ≤ (L + 1) * n * (A * P * C) * (Q * D * n) := Nat.mul_le_mul le_rfl hQD
    _ = (L + 1) * (n * P * Q * n) * (A * C * D) := by ring


/-! ### Registers and frames -/

def rH : Reg := rg 64
def rD : Reg := rg 72
def rZ : Reg := rg 73
def rP : Reg := rg 75
def rG : Reg := rg 77

instance scrDec (tb k : ℕ) (q : Reg) : Decidable (Scr tb k q) :=
  inferInstanceAs (Decidable (tb ≤ q.val ∧ q.val < tb + k))

/-- Registers, catalytic tape, output and catalytic head are untouched outside `S`. -/
def Fr (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ s'.ch = s.ch

theorem Fr.refl (S : Reg → Prop) (s : St NR) : Fr S s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Fr.trans {S : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : Fr S s₁ s₂) (h₂ : Fr S s₂ s₃) :
    Fr S s₁ s₃ :=
  ⟨fun q hq => (h₂.1 q hq).trans (h₁.1 q hq), h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem Fr.mono {S S' : Reg → Prop} {s s' : St NR} (h : Fr S s s') (hS : ∀ q, S q → S' q) :
    Fr S' s s' :=
  ⟨fun q hq => h.1 q (fun h' => hq (hS q h')), h.2⟩

theorem Fr.set {S : Reg → Prop} {s₀ s : St NR} (h : Fr S s₀ s) {r : Reg} (hr : S r) (v : ℕ) :
    Fr S s₀ (setReg s r v) :=
  ⟨fun q hq => by
    rw [setReg_reg_ne _ _ (fun (e : q = r) => hq (e ▸ hr))]; exact h.1 q hq, h.2.1, h.2.2.1,
    h.2.2.2⟩

theorem Fr.ih {S : Reg → Prop} {s₀ s : St NR} (h : Fr S s₀ s) (v : ℕ) :
    Fr S s₀ { s with ih := v } := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

abbrev FR (q : Reg) : Prop := q = rD ∨ q = rH
abbrev FS (q : Reg) : Prop := q = rP ∨ q = rD ∨ q = rH

theorem FR_FS : ∀ q, FR q → FS q :=
  fun _ h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))

theorem FS_12 : ∀ q, FS q → Scr 64 12 q := by
  rintro q (rfl | rfl | rfl) <;> decide

theorem FR_12 : ∀ q, FR q → Scr 64 12 q := fun q h => FS_12 q (FR_FS q h)

theorem FSc_12 {c : Reg} (hc : Scr 64 12 c) : ∀ q, (FS q ∨ q = c) → Scr 64 12 q := by
  rintro q (h | rfl)
  · exact FS_12 q h
  · exact hc

theorem sem_inc_self (s : St NR) (r : Reg) :
    (Op.sem x w (.inc r) s).reg r = (s.reg r + 1) % 2 ^ w := by simp [Op.sem, setReg]

theorem sem_inc_ne (s : St NR) (r q : Reg) (h : q ≠ r) :
    (Op.sem x w (.inc r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem sem_inc_val (s : St NR) (r : Reg) (v : ℕ) (h : s.reg r = v) (hv : v + 1 < 2 ^ w) :
    (Op.sem x w (.inc r) s).reg r = v + 1 := by
  rw [sem_inc_self, h, Nat.mod_eq_of_lt hv]

theorem sem_clr_self (s : St NR) (r : Reg) : (Op.sem x w (.clr r) s).reg r = 0 := by
  simp [Op.sem, setReg]

theorem sem_clr_ne (s : St NR) (r q : Reg) (h : q ≠ r) :
    (Op.sem x w (.clr r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem sem_mov_self (s : St NR) (r t : Reg) : (Op.sem x w (.mov r t) s).reg r = s.reg t := by
  simp [Op.sem, setReg]

theorem sem_mov_ne (s : St NR) (r t q : Reg) (h : q ≠ r) :
    (Op.sem x w (.mov r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

/-! ### Program fragments -/

theorem inSym_true (s : St NR) : Cond.eval x (.inSym (some true)) s = inBit x s.ih := by
  simp only [Cond.eval, inSymAt, inBit]
  by_cases h : s.ih = 0
  · simp [h]
  · rw [if_neg h, if_neg h, List.getD_eq_getElem?_getD]
    cases x[s.ih - 1]? with
    | none => rfl
    | some b => cases b <;> rfl

/-- `rD := ` the input bit at head position `reg p` (`0` at position `0` or beyond the end). -/
def rdAt (p : Reg) : Prog NR :=
  .seq inHome (.seq (.op (.mov rH p)) (.seq (inFwd rH)
    (.ite (.inSym (some true)) (.seq (.op (.clr rD)) (.op (.inc rD))) (.op (.clr rD)))))

theorem rdAt_spec (p : Reg) (hw : 1 < 2 ^ w) (s : St NR)
    (hok : RegOK w s) (hih : s.ih ≤ x.length + 1) (hp : s.reg p ≤ x.length + 1) :
    ∃ s' t, Exec x w (rdAt p) s s' t ∧ s'.reg rD = (if inBit x (s.reg p) then 1 else 0) ∧
      Fr FR s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧ t ≤ 6 * (x.length + 2) := by
  have h1 := exec_inHome (x := x) (w := w) s.ih s rfl
  obtain ⟨s1, hs1⟩ : ∃ s1 : St NR, s1 = { s with ih := 0 } := ⟨_, rfl⟩
  rw [← hs1] at h1
  have ok1 : RegOK w s1 := by rw [hs1]; exact hok
  have f1 : Fr FR s s1 := by rw [hs1]; exact (Fr.refl _ s).ih 0
  have p1 : s1.reg p = s.reg p := by rw [hs1]
  have i1 : s1.ih = 0 := by rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ s2 : St NR, s2 = setReg s1 rH (s1.reg p) := ⟨_, rfl⟩
  have h2 : Exec x w (.op (.mov rH p)) s1 s2 1 := by rw [hs2]; exact .op _ _
  have ok2 : RegOK w s2 := by rw [hs2]; exact ok1.setReg (ok1 p)
  have f2 : Fr FR s s2 := by rw [hs2]; exact f1.set (Or.inr rfl) _
  have H2 : s2.reg rH = s.reg p := by rw [hs2, setReg_reg_self, p1]
  have i2 : s2.ih = 0 := by rw [hs2]; exact i1
  have h3 := exec_inFwd (x := x) (w := w) rH (s.reg p) s2 H2 (by rw [i2]; omega)
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = { setReg s2 rH 0 with ih := s2.ih + s.reg p } :=
    ⟨_, rfl⟩
  rw [← hs3] at h3
  have ok3 : RegOK w s3 := by rw [hs3]; exact ok2.setReg (by omega)
  have f3 : Fr FR s s3 := by rw [hs3]; exact (f2.set (Or.inr rfl) 0).ih _
  have i3 : s3.ih = s.reg p := by
    rw [hs3]; show s2.ih + s.reg p = _; rw [i2, Nat.zero_add]
  have c3 : Cond.eval x (.inSym (some true)) s3 = inBit x (s.reg p) := by rw [inSym_true, i3]
  cases hb : inBit x (s.reg p) with
  | true =>
    rw [hb] at c3
    refine ⟨_, _, .seq h1 (.seq h2 (.seq h3 (.iteT c3 (.seq (.op (.clr rD) _) (.op (.inc rD) _))))),
      ?_, ?_, (ok3.sem _).sem _, ?_, ?_⟩
    · rw [sem_inc_self, sem_clr_self, if_pos rfl]; exact Nat.mod_eq_of_lt hw
    · exact (f3.set (Or.inl rfl) _).set (Or.inl rfl) _
    · show s3.ih ≤ x.length + 1
      rw [i3]; exact hp
    · omega
  | false =>
    rw [hb] at c3
    refine ⟨_, _, .seq h1 (.seq h2 (.seq h3 (.iteF c3 (.op (.clr rD) _)))),
      ?_, ?_, ok3.sem _, ?_, ?_⟩
    · rw [sem_clr_self]; rfl
    · exact f3.set (Or.inl rfl) _
    · show s3.ih ≤ x.length + 1
      rw [i3]; exact hp
    · omega

/-- Read the bit at head position `rP` into `rD` and advance `rP`. -/
def nx : Prog NR := .seq (rdAt rP) (.op (.inc rP))

theorem nx_spec (hn : x.length + 2 < 2 ^ w) (s : St NR) (p : ℕ) (hok : RegOK w s)
    (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = p) (hp : p ≤ x.length) :
    ∃ s' t, Exec x w nx s s' t ∧ s'.reg rP = p + 1 ∧
      s'.reg rD = (if inBit x p then 1 else 0) ∧ Fr FS s s' ∧ RegOK w s' ∧
      s'.ih ≤ x.length + 1 ∧ t ≤ 6 * (x.length + 2) + 1 := by
  obtain ⟨s1, t1, he1, hD1, hF1, hok1, hih1, ht1⟩ :=
    rdAt_spec rP (by omega) s hok hih (by omega)
  have hP1 : s1.reg rP = p := (hF1.1 rP (by decide)).trans hP
  refine ⟨_, _, .seq he1 (.op (.inc rP) _), ?_, ?_, ?_, hok1.sem _, hih1, by omega⟩
  · rw [sem_inc_self, hP1]; exact Nat.mod_eq_of_lt (by omega)
  · rw [sem_inc_ne _ _ _ (by decide), hD1, hP]
  · exact (hF1.mono FR_FS).set (Or.inl rfl) _

/-- With `rP` at the start of a unary field `1^k 0`: add `k` to `c` and move `rP` past the field. -/
def cntU (c : Reg) : Prog NR := .seq nx (.loop (.neg (.zero rD)) (.seq (.op (.inc c)) nx))

theorem cntU_spec (c : Reg) (hc : ¬ FS c) (hn : x.length + 2 < 2 ^ w) (s : St NR) (a k v : ℕ)
    (hok : RegOK w s) (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = a + 1)
    (hat : At x a (unary k)) (hv : s.reg c = v) (hvk : v + k < 2 ^ w) :
    ∃ s' t, Exec x w (cntU c) s s' t ∧ s'.reg rP = a + k + 2 ∧ s'.reg c = v + k ∧
      Fr (fun q => FS q ∨ q = c) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧
      t ≤ cU (x.length + 2) := by
  have hlen := hat.ulen
  have hPc : rP ≠ c := fun e => hc (Or.inl e.symm)
  obtain ⟨s1, t1, he1, hP1, hD1, hF1, hok1, hih1, ht1⟩ :=
    nx_spec hn s (a + 1) hok hih hP (by omega)
  have hc1 : s1.reg c = v := (hF1.1 c hc).trans hv
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero rD))
    (p := .seq (.op (.inc c)) nx)
    (fun s' => ∃ j, j ≤ k ∧ s'.reg rP = a + j + 2 ∧ s'.reg c = v + j ∧
      s'.reg rD = (if inBit x (a + j + 1) then 1 else 0) ∧
      Fr (fun q => FS q ∨ q = c) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1)
    (fun s' => a + k + 2 - s'.reg rP) (6 * (x.length + 2) + 2)
    (by
      rintro s' ⟨j, hj, hPj, hcj, hDj, hFj, hokj, hihj⟩ hcond
      have hbit : inBit x (a + j + 1) = true := by
        by_contra hb
        rw [Bool.not_eq_true] at hb
        rw [hb] at hDj
        simp [Cond.eval, hDj] at hcond
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · have hjk' : j = k := le_antisymm hj h
          subst hjk'
          rw [hat.zero] at hbit
          exact absurd hbit (by simp)
      obtain ⟨s2, hs2⟩ : ∃ s2 : St NR, s2 = Op.sem x w (.inc c) s' := ⟨_, rfl⟩
      have he2 : Exec x w (.op (.inc c)) s' s2 1 := by rw [hs2]; exact .op _ _
      have hc2 : s2.reg c = v + j + 1 := by
        rw [hs2]; exact sem_inc_val _ _ _ hcj (by omega)
      have hP2 : s2.reg rP = a + j + 2 := by rw [hs2, sem_inc_ne _ _ _ hPc, hPj]
      have hok2 : RegOK w s2 := by rw [hs2]; exact hokj.sem _
      have hih2 : s2.ih ≤ x.length + 1 := by rw [hs2]; exact hihj
      have hF2 : Fr (fun q => FS q ∨ q = c) s s2 := by
        rw [hs2]; exact hFj.set (Or.inr rfl) _
      obtain ⟨s3, t3, he3, hP3, hD3, hF3, hok3, hih3, ht3⟩ :=
        nx_spec hn s2 (a + j + 2) hok2 hih2 hP2 (by omega)
      refine ⟨s3, 1 + t3, .seq he2 he3,
        ⟨⟨j + 1, hjk, ?_, ?_, ?_, ?_, hok3, hih3⟩, ?_⟩, by omega⟩
      · rw [hP3]; omega
      · rw [hF3.1 c hc, hc2]; omega
      · rw [hD3, show a + (j + 1) + 1 = a + j + 2 by omega]
      · exact hF2.trans (hF3.mono (fun q h => Or.inl h))
      · show a + k + 2 - s3.reg rP < a + k + 2 - s'.reg rP
        rw [hP3, hPj]; omega)
  obtain ⟨s4, t4, he4, ⟨⟨j, hj, hPj, hcj, hDj, hFj, hokj, hihj⟩, hcond⟩, ht4⟩ := hloop s1
    ⟨0, Nat.zero_le _, hP1, hc1, hD1, hF1.mono (fun q h => Or.inl h), hok1, hih1⟩
  have hD0 : s4.reg rD = 0 := by simpa [Cond.eval] using hcond
  have hjk : j = k := by
    rcases Nat.lt_or_ge j k with h | h
    · rw [hat.one h, if_pos rfl] at hDj
      rw [hDj] at hD0
      exact absurd hD0 (by norm_num)
    · exact le_antisymm hj h
  subst hjk
  refine ⟨s4, t1 + t4, .seq he1 he4, hPj, hcj, hFj, hokj, hihj, ?_⟩
  rw [hP1] at ht4
  have e : a + j + 2 - (a + 1 + 1) + 1 = j + 1 := by omega
  rw [e] at ht4
  unfold cU
  calc t1 + t4 ≤ (6 * (x.length + 2) + 1) + (j + 1) * (6 * (x.length + 2) + 2 + 1) :=
        Nat.add_le_add ht1 ht4
    _ ≤ (j + 2) * (6 * (x.length + 2) + 3) := cnt_time _ _
    _ ≤ (x.length + 2) * (6 * (x.length + 2) + 3) := Nat.mul_le_mul_right _ (by omega)

/-- `c := k` for the unary field `1^k 0` at `rP`, and move `rP` past it. -/
def clrCnt (c : Reg) : Prog NR := .seq (.op (.clr c)) (cntU c)

theorem clrCnt_spec (c : Reg) (hc : ¬ FS c) (hn : x.length + 2 < 2 ^ w) (s : St NR) (a k : ℕ)
    (hok : RegOK w s) (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = a + 1)
    (hat : At x a (unary k)) :
    ∃ s' t, Exec x w (clrCnt c) s s' t ∧ s'.reg rP = a + k + 2 ∧ s'.reg c = k ∧
      Fr (fun q => FS q ∨ q = c) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧
      t ≤ cU (x.length + 2) + 1 := by
  have hlen := hat.ulen
  have hPc : rP ≠ c := fun e => hc (Or.inl e.symm)
  obtain ⟨s1, hs1⟩ : ∃ s1 : St NR, s1 = Op.sem x w (.clr c) s := ⟨_, rfl⟩
  have he1 : Exec x w (.op (.clr c)) s s1 1 := by rw [hs1]; exact .op _ _
  have hc1 : s1.reg c = 0 := by rw [hs1, sem_clr_self]
  have hP1 : s1.reg rP = a + 1 := by rw [hs1, sem_clr_ne _ _ _ hPc, hP]
  have hok1 : RegOK w s1 := by rw [hs1]; exact hok.sem _
  have hih1 : s1.ih ≤ x.length + 1 := by rw [hs1]; exact hih
  have hF1 : Fr (fun q => FS q ∨ q = c) s s1 := by
    rw [hs1]; exact (Fr.refl _ s).set (Or.inr rfl) _
  obtain ⟨s2, t2, he2, hP2, hc2, hF2, hok2, hih2, ht2⟩ :=
    cntU_spec c hc hn s1 a k 0 hok1 hih1 hP1 hat hc1 (by omega)
  exact ⟨s2, _, .seq he1 he2, hP2, by rw [hc2, Nat.zero_add], hF1.trans hF2, hok2, hih2,
    by omega⟩

/-! ### Tools for this proof -/

def rE : Reg := rg 80
def rWp : Reg := rg 81
def rBlk : Reg := rg 82
def rBase : Reg := rg 83
def rAE : Reg := rg 84
def rWl : Reg := rg 85
def rAddr : Reg := rg 86
def rAcc : Reg := rg 87
def rT : Reg := rg 88
def rT2 : Reg := rg 89
def rX : Reg := rg 90
def rX2 : Reg := rg 91
def rX3 : Reg := rg 92

/-- Frame for arithmetic fragments: only the registers in `S` change. -/
def FrA (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ s'.ch = s.ch ∧
    s'.ih = s.ih

theorem FrA.refl (S : Reg → Prop) (s : St NR) : FrA S s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem FrA.trans {S : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : FrA S s₁ s₂) (h₂ : FrA S s₂ s₃) :
    FrA S s₁ s₃ :=
  ⟨fun q hq => (h₂.1 q hq).trans (h₁.1 q hq), h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem FrA.mono {S S' : Reg → Prop} {s s' : St NR} (h : FrA S s s') (hS : ∀ q, S q → S' q) :
    FrA S' s s' :=
  ⟨fun q hq => h.1 q (fun h' => hq (hS q h')), h.2⟩

theorem FrA.set {S : Reg → Prop} {s₀ s : St NR} (h : FrA S s₀ s) {r : Reg} (hr : S r) (v : ℕ) :
    FrA S s₀ (setReg s r v) :=
  ⟨fun q hq => by
    rw [setReg_reg_ne _ _ (fun (e : q = r) => hq (e ▸ hr))]; exact h.1 q hq, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2⟩

/-- Frame on the registers below 96: only those whose number satisfies `S` change. -/
def FrV (S : ℕ → Prop) (s s' : St NR) : Prop :=
  ∀ r : Reg, r.val < 96 → ¬ S r.val → s'.reg r = s.reg r

theorem FrV.refl (S : ℕ → Prop) (s : St NR) : FrV S s s := fun _ _ _ => rfl

theorem FrV.trans {S : ℕ → Prop} {s₁ s₂ s₃ : St NR} (h₁ : FrV S s₁ s₂) (h₂ : FrV S s₂ s₃) :
    FrV S s₁ s₃ := fun r hr hS => (h₂ r hr hS).trans (h₁ r hr hS)

theorem FrV.mono {S S' : ℕ → Prop} {s s' : St NR} (h : FrV S s s') (hS : ∀ v, S v → S' v) :
    FrV S' s s' := fun r hr hS' => h r hr (fun h' => hS' (hS _ h'))

theorem FrA.toV {S : Reg → Prop} {S' : ℕ → Prop} {s s' : St NR} (h : FrA S s s')
    (hS : ∀ q, S q → S' q.val) : FrV S' s s' := fun r _ hr => h.1 r (fun hq => hr (hS r hq))

theorem FrV.set {S : ℕ → Prop} {s₀ s : St NR} (h : FrV S s₀ s) {r : Reg} (hr : S r.val)
    (v : ℕ) : FrV S s₀ (setReg s r v) := fun q hq hS => by
  rw [setReg_reg_ne _ _ (fun (e : q = r) => hS (e ▸ hr))]; exact h q hq hS

abbrev Scell (v : ℕ) : Prop := v = 67 ∨ v = 68 ∨ 87 ≤ v
abbrev Ssc (v : ℕ) : Prop := (66 ≤ v ∧ v ≤ 68) ∨ 86 ≤ v
abbrev Se (v : ℕ) : Prop := (65 ≤ v ∧ v ≤ 70) ∨ 84 ≤ v
abbrev Sg (v : ℕ) : Prop := (64 ≤ v ∧ v ≤ 70) ∨ 83 ≤ v
abbrev S64 (v : ℕ) : Prop := 64 ≤ v

theorem Scell_Ssc : ∀ v, Scell v → Ssc v := fun v h => by unfold Scell at h; unfold Ssc; omega
theorem Ssc_Se : ∀ v, Ssc v → Se v := fun v h => by unfold Ssc at h; unfold Se; omega
theorem Se_Sg : ∀ v, Se v → Sg v := fun v h => by unfold Se at h; unfold Sg; omega
theorem Sg_S64 : ∀ v, Sg v → S64 v := fun v h => by unfold Sg at h; unfold S64; omega
theorem Scell_S64 : ∀ v, Scell v → S64 v := fun v h => by unfold Scell at h; unfold S64; omega

section core

variable {pre : List Bool} {I : Instance} {b L c : ℕ}

theorem cs_mono {c' : ℕ} {s : St NR} (h : CoreState pre I b L w c s) (hc : c' ≤ c) :
    CoreState pre I b L w c' s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, le_trans (Nat.mul_le_mul_right _ hc) h9⟩

theorem cs_up {c' : ℕ} {s s' : St NR} (h : CoreState pre I b L w c' s')
    (h0 : CoreState pre I b L w c s) : CoreState pre I b L w c s' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2⟩

theorem cs_frame {s s' : St NR} (h : CoreState pre I b L w c s) (ok : RegOK w s')
    (hr : ∀ q : Reg, q.val < 4 → s'.reg q = s.reg q)
    (hih : s'.ih ≤ (pre ++ I.encode).length + 1)
    (hch : s'.ch ≤ (Layout.mk I.gates.length b L).size)
    (hlen : s'.cat.length = s.cat.length) : CoreState pre I b L w c s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨ok, ?_, ?_, ?_, ?_, hih, hch, by rw [hlen]; exact h8, h9⟩
  · rw [hr _ (by decide), h2]
  · rw [hr _ (by decide), h3]
  · rw [hr _ (by decide), h4]
  · rw [hr _ (by decide), h5]

theorem cs_frA {S : Reg → Prop} {s s' : St NR} (h : CoreState pre I b L w c s)
    (hF : FrA S s s') (hS : ∀ q : Reg, S q → 4 ≤ q.val) (ok : RegOK w s') :
    CoreState pre I b L w c s' :=
  cs_frame h ok (fun q hq => hF.1 q (fun hS' => by have := hS q hS'; omega))
    (by rw [hF.2.2.2.2]; exact h.2.2.2.2.2.1) (by rw [hF.2.2.2.1]; exact h.2.2.2.2.2.2.1)
    (by rw [hF.2.1])

end core

/-! ### Single steps -/

theorem st_set (o : Op NR) (r : Reg) (v : ℕ) (s : St NR) (h : o.sem x w s = setReg s r v) :
    ∃ s', Exec x w (.op o) s s' 1 ∧ s'.reg r = v ∧ FrA (fun q => q = r) s s' :=
  ⟨_, .op o s, by rw [h, setReg_reg_self], by
    rw [h]; exact ⟨fun q hq => setReg_reg_ne _ _ hq, rfl, rfl, rfl, rfl⟩⟩

theorem st_clr (r : Reg) (s : St NR) :
    ∃ s', Exec x w (.op (.clr r)) s s' 1 ∧ s'.reg r = 0 ∧ FrA (fun q => q = r) s s' :=
  st_set (.clr r) r 0 s rfl

theorem st_mov (r t : Reg) (s : St NR) :
    ∃ s', Exec x w (.op (.mov r t)) s s' 1 ∧ s'.reg r = s.reg t ∧ FrA (fun q => q = r) s s' :=
  st_set (.mov r t) r (s.reg t) s rfl

theorem st_dec (r : Reg) (s : St NR) :
    ∃ s', Exec x w (.op (.dec r)) s s' 1 ∧ s'.reg r = s.reg r - 1 ∧ FrA (fun q => q = r) s s' :=
  st_set (.dec r) r (s.reg r - 1) s rfl

theorem st_inc (r : Reg) (s : St NR) (h : s.reg r + 1 < 2 ^ w) :
    ∃ s', Exec x w (.op (.inc r)) s s' 1 ∧ s'.reg r = s.reg r + 1 ∧ FrA (fun q => q = r) s s' :=
  st_set (.inc r) r (s.reg r + 1) s (by
    show setReg s r ((s.reg r + 1) % 2 ^ w) = _
    rw [Nat.mod_eq_of_lt h])

theorem st_add (r t : Reg) (s : St NR) (h : s.reg r + s.reg t < 2 ^ w) :
    ∃ s', Exec x w (.op (.add r t)) s s' 1 ∧ s'.reg r = s.reg r + s.reg t ∧
      FrA (fun q => q = r) s s' :=
  st_set (.add r t) r (s.reg r + s.reg t) s (by
    show setReg s r ((s.reg r + s.reg t) % 2 ^ w) = _
    rw [Nat.mod_eq_of_lt h])

theorem st_shl (r : Reg) (s : St NR) (h : 2 * s.reg r < 2 ^ w) :
    ∃ s', Exec x w (.op (.shl r)) s s' 1 ∧ s'.reg r = 2 * s.reg r ∧ FrA (fun q => q = r) s s' :=
  st_set (.shl r) r (2 * s.reg r) s (by
    show setReg s r ((2 * s.reg r) % 2 ^ w) = _
    rw [Nat.mod_eq_of_lt h])

/-! ### Loop rules -/

/-- Repeat `body` as many times as register `t` says, counting `t` down. -/
theorem rep_rule {t : Reg} {body : Prog NR} (J : ℕ → St NR → Prop) (N B : ℕ)
    (hbody : ∀ k s, k < N → J k s → s.reg t = N - k →
      Terminates x w body s
        (fun s' => J (k + 1) (setReg s' t (N - k - 1)) ∧ s'.reg t = N - k) B) :
    ∀ s, J 0 s → s.reg t = N →
      Terminates x w (.loop (.neg (.zero t)) (.seq body (.op (.dec t)))) s
        (fun s' => J N s' ∧ s'.reg t = 0) ((N + 1) * (B + 2)) := by
  intro s hJ ht
  have key := Terminates.loop (x := x) (w := w) (c := .neg (.zero t))
    (p := .seq body (.op (.dec t)))
    (fun s => ∃ k, k ≤ N ∧ J k s ∧ s.reg t = N - k) (fun s => s.reg t) (B + 1)
    (by
      rintro s ⟨k, hk, hJk, htk⟩ hc
      have hne : s.reg t ≠ 0 := by simpa [Cond.eval] using hc
      have hkN : k < N := by omega
      obtain ⟨s', t', he, ⟨hJ', ht'⟩, hB⟩ := hbody k s hkN hJk htk
      refine ⟨_, t' + 1, .seq he (.op (.dec t) s'), ⟨⟨k + 1, hkN, ?_, ?_⟩, ?_⟩, by omega⟩
      · show J (k + 1) (setReg s' t (s'.reg t - 1))
        rw [ht']; exact hJ'
      · show (setReg s' t (s'.reg t - 1)).reg t = N - (k + 1)
        rw [setReg_reg_self, ht']; omega
      · show (setReg s' t (s'.reg t - 1)).reg t < s.reg t
        rw [setReg_reg_self, ht', htk]; omega)
    s ⟨0, Nat.zero_le _, hJ, by omega⟩
  refine key.mono ?_ (by
    show (s.reg t + 1) * (B + 1 + 1) ≤ (N + 1) * (B + 2)
    rw [ht])
  rintro s' ⟨⟨k, hk, hJk, htk⟩, hc⟩
  have h0 : s'.reg t = 0 := by simpa [Cond.eval] using hc
  have : k = N := by omega
  subst this
  exact ⟨hJk, h0⟩

/-- Counting loop whose invariant may mention the loop variable. -/
theorem forUp' {i n : Reg} {body : Prog NR} (J : ℕ → St NR → Prop) (N B : ℕ)
    (hN : N < 2 ^ w) (hin : i ≠ n)
    (hbody : ∀ k s, k < N → J k s → s.reg i = k → s.reg n = N →
      Terminates x w body s
        (fun s' => J (k + 1) (setReg s' i (k + 1)) ∧ s'.reg i = k ∧ s'.reg n = N) B) :
    ∀ s, J 0 s → s.reg i = 0 → s.reg n = N →
      Terminates x w (forUp i n body) s (fun s' => J N s' ∧ s'.reg i = N ∧ s'.reg n = N)
        ((N + 1) * (B + 2)) := by
  intro s hI hi hn
  have key := Terminates.loop (x := x) (w := w) (c := .lt i n)
    (p := .seq body (.op (.inc i)))
    (fun s => ∃ k, k ≤ N ∧ J k s ∧ s.reg i = k ∧ s.reg n = N) (fun s => N - s.reg i) (B + 1)
    (by
      rintro s ⟨k, hk, hIk, hik, hnk⟩ hc
      simp only [Cond.eval, decide_eq_true_eq] at hc
      have hkN : k < N := by omega
      obtain ⟨s', t', he, ⟨hI', hi', hn'⟩, hB⟩ := hbody k s hkN hIk hik hnk
      have hs' : Op.sem x w (.inc i) s' = setReg s' i (k + 1) := by
        show setReg s' i ((s'.reg i + 1) % 2 ^ w) = _
        rw [hi', Nat.mod_eq_of_lt (by omega)]
      refine ⟨_, t' + 1, .seq he (.op (.inc i) s'), ⟨⟨k + 1, hkN, ?_, ?_, ?_⟩, ?_⟩, by omega⟩
      · rw [hs']; exact hI'
      · rw [hs', setReg_reg_self]
      · rw [hs', setReg_reg_ne _ _ hin.symm, hn']
      · rw [hs']
        show N - (setReg s' i (k + 1)).reg i < N - s.reg i
        rw [setReg_reg_self, hik]; omega)
    s ⟨0, Nat.zero_le _, hI, hi, hn⟩
  refine key.mono ?_ (by
    show (N - s.reg i + 1) * (B + 1 + 1) ≤ (N + 1) * (B + 2)
    rw [hi]
    exact le_refl _)
  rintro s' ⟨⟨k, hk, hIk, hik, hnk⟩, hc⟩
  simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
  have : k = N := by omega
  subst this
  exact ⟨hIk, hik, hnk⟩

/-! ### Arithmetic fragments -/

/-- `r := r * 2 ^ src` (scratch `t`). -/
def shlBy (r t src : Reg) : Prog NR :=
  .seq (.op (.mov t src)) (.loop (.neg (.zero t)) (.seq (.op (.shl r)) (.op (.dec t))))

theorem shlBy_spec (r t src : Reg) (hrt : r ≠ t) (s : St NR) (v k : ℕ) (hv : s.reg r = v)
    (hk : s.reg src = k) (hlt : v * 2 ^ k < 2 ^ w) :
    Terminates x w (shlBy r t src) s
      (fun s' => s'.reg r = v * 2 ^ k ∧ FrA (fun q => q = r ∨ q = t) s s') (3 * k + 4) := by
  obtain ⟨s1, he1, hv1, hF1⟩ := st_mov (x := x) (w := w) t src s
  have hF1' : FrA (fun q => q = r ∨ q = t) s s1 := hF1.mono (fun q h => Or.inr h)
  have hloop := rep_rule (x := x) (w := w) (t := t) (body := .op (.shl r))
    (fun i s' => s'.reg r = v * 2 ^ i ∧ FrA (fun q => q = r ∨ q = t) s s') k 1
    (by
      rintro i s' hi ⟨hr, hF⟩ ht
      obtain ⟨s'', he, hv', hF'⟩ := st_shl (x := x) (w := w) r s' (by
        rw [hr]
        calc 2 * (v * 2 ^ i) = v * 2 ^ (i + 1) := by ring
          _ ≤ v * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)
          _ < 2 ^ w := hlt)
      refine ⟨s'', 1, he, ⟨⟨?_, ?_⟩, ?_⟩, le_rfl⟩
      · rw [setReg_reg_ne _ _ hrt, hv', hr]; ring
      · exact (hF.trans (hF'.mono (fun q h => Or.inl h))).set (Or.inr rfl) _
      · rw [hF'.1 t (fun e => hrt e.symm), ht])
    s1 ⟨by rw [hF1.1 r hrt, hv, pow_zero, Nat.mul_one], hF1'⟩ (by rw [hv1, hk])
  obtain ⟨s2, t2, he2, ⟨⟨hr2, hF2⟩, -⟩, ht2⟩ := hloop
  exact ⟨s2, 1 + t2, .seq he1 he2, ⟨hr2, hF2⟩, by omega⟩

/-- `r := r + cnt * a` (scratch `t`). -/
def addTimes (r t a cnt : Reg) : Prog NR :=
  .seq (.op (.mov t cnt)) (.loop (.neg (.zero t)) (.seq (.op (.add r a)) (.op (.dec t))))

theorem addTimes_spec (r t a cnt : Reg) (hrt : r ≠ t) (hat : a ≠ t) (har : a ≠ r) (s : St NR)
    (v m k : ℕ) (hv : s.reg r = v) (ha : s.reg a = m) (hk : s.reg cnt = k)
    (hlt : v + k * m < 2 ^ w) :
    Terminates x w (addTimes r t a cnt) s
      (fun s' => s'.reg r = v + k * m ∧ FrA (fun q => q = r ∨ q = t) s s') (3 * k + 4) := by
  obtain ⟨s1, he1, hv1, hF1⟩ := st_mov (x := x) (w := w) t cnt s
  have hF1' : FrA (fun q => q = r ∨ q = t) s s1 := hF1.mono (fun q h => Or.inr h)
  have hloop := rep_rule (x := x) (w := w) (t := t) (body := .op (.add r a))
    (fun i s' => s'.reg r = v + i * m ∧ FrA (fun q => q = r ∨ q = t) s s') k 1
    (by
      rintro i s' hi ⟨hr, hF⟩ ht
      have ha' : s'.reg a = m := by
        rw [hF.1 a (fun h => h.elim har hat), ha]
      have hle : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right _ hi
      have hexp : (i + 1) * m = i * m + m := by ring
      obtain ⟨s'', he, hv', hF'⟩ := st_add (x := x) (w := w) r a s' (by
        rw [hr, ha']; omega)
      refine ⟨s'', 1, he, ⟨⟨?_, ?_⟩, ?_⟩, le_rfl⟩
      · rw [setReg_reg_ne _ _ hrt, hv', hr, ha']; omega
      · exact (hF.trans (hF'.mono (fun q h => Or.inl h))).set (Or.inr rfl) _
      · rw [hF'.1 t (fun e => hrt e.symm), ht])
    s1 ⟨by rw [hF1.1 r hrt, hv, Nat.zero_mul, Nat.add_zero], hF1'⟩ (by rw [hv1, hk])
  obtain ⟨s2, t2, he2, ⟨⟨hr2, hF2⟩, -⟩, ht2⟩ := hloop
  exact ⟨s2, 1 + t2, .seq he1 he2, ⟨hr2, hF2⟩, by omega⟩

/-- `r := r + K` for a literal `K`. -/
def incK : ℕ → Reg → Prog NR
  | 0, _ => .skip
  | K + 1, r => .seq (.op (.inc r)) (incK K r)

theorem incK_spec (r : Reg) : ∀ (K : ℕ) (s : St NR) (v : ℕ), s.reg r = v → v + K < 2 ^ w →
    Terminates x w (incK K r) s (fun s' => s'.reg r = v + K ∧ FrA (fun q => q = r) s s') K := by
  intro K
  induction K with
  | zero =>
    intro s v hv _
    exact ⟨s, 0, .skip s, ⟨hv, FrA.refl _ _⟩, le_rfl⟩
  | succ K ih =>
    intro s v hv hlt
    obtain ⟨s1, he1, hv1, hF1⟩ := st_inc (x := x) (w := w) r s (by rw [hv]; omega)
    obtain ⟨s2, t2, he2, ⟨hv2, hF2⟩, ht2⟩ := ih s1 (v + 1) (by rw [hv1, hv]) (by omega)
    exact ⟨s2, 1 + t2, .seq he1 he2, ⟨by rw [hv2]; omega, hF1.trans hF2⟩, by omega⟩

/-- `r := 2 ^ src` (scratch `rT`). -/
def pow2 (r src : Reg) : Prog NR :=
  .seq (.op (.clr r)) (.seq (.op (.inc r)) (shlBy r rT src))

theorem pow2_spec (r src : Reg) (hrt : r ≠ rT) (hsr : src ≠ r) (s : St NR) (k : ℕ)
    (hk : s.reg src = k) (hlt : 2 ^ k < 2 ^ w) :
    Terminates x w (pow2 r src) s
      (fun s' => s'.reg r = 2 ^ k ∧ FrA (fun q => q = r ∨ q = rT) s s') (3 * k + 6) := by
  have h1 : 1 < 2 ^ w := lt_of_le_of_lt Nat.one_le_two_pow hlt
  obtain ⟨s1, he1, hv1, hF1⟩ := st_clr (x := x) (w := w) r s
  obtain ⟨s2, he2, hv2, hF2⟩ := st_inc (x := x) (w := w) r s1 (by rw [hv1]; omega)
  have hF12 := hF1.trans hF2
  obtain ⟨s3, t3, he3, ⟨hv3, hF3⟩, ht3⟩ := shlBy_spec (x := x) (w := w) r rT src hrt s2 1 k
    (by rw [hv2, hv1]) (by rw [hF12.1 src hsr, hk]) (by rw [Nat.one_mul]; exact hlt)
  exact ⟨s3, 1 + (1 + t3), .seq he1 (.seq he2 he3), ⟨by rw [hv3, Nat.one_mul],
    (hF12.mono (fun q h => Or.inl h)).trans hF3⟩, by omega⟩

/-! ### Reading the number of gates -/

def readG : Prog NR :=
  .seq (.op (.mov rP (rg 3))) (.seq (.op (.inc rP)) (.seq (clrCnt rZ) (clrCnt rG)))

theorem readG_spec (pre : List Bool) (I : Instance) (x : List Bool) (hx : x = pre ++ I.encode)
    (hn : x.length + 2 < 2 ^ w) (s : St NR) (hok : RegOK w s) (hih : s.ih ≤ x.length + 1)
    (h3 : s.reg (rg 3) = pre.length) :
    ∃ s' t, Exec x w readG s s' t ∧ s'.reg rG = I.gates.length ∧ Fr (Scr 64 16) s s' ∧
      RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧ t ≤ 2 * cU (x.length + 2) + 4 := by
  have hsh := shape2 pre I
  rw [← hx] at hsh
  obtain ⟨hDa, hGa⟩ := hsh
  have hDn := hDa.ulen
  have hGn := hGa.ulen
  obtain ⟨sA, hsA⟩ : ∃ sA : St NR,
    sA = Op.sem x w (.inc rP) (Op.sem x w (.mov rP (rg 3)) s) := ⟨_, rfl⟩
  have hPA : sA.reg rP = pre.length + 1 := by
    rw [hsA]
    exact sem_inc_val _ _ _ (by rw [sem_mov_self, h3]) (by omega)
  have hokA : RegOK w sA := by rw [hsA]; exact (hok.sem _).sem _
  have hihA : sA.ih ≤ x.length + 1 := by rw [hsA]; exact hih
  have hFA : Fr (Scr 64 16) s sA := by
    rw [hsA]; exact ((Fr.refl _ s).set (by decide) _).set (by decide) _
  obtain ⟨sB, tB, heB, hPB, -, hFB, hokB, hihB, htB⟩ :=
    clrCnt_spec rZ (by decide) hn sA pre.length I.depthBound hokA hihA hPA hDa
  obtain ⟨sC, tC, heC, hPC, hGC, hFC, hokC, hihC, htC⟩ :=
    clrCnt_spec rG (by decide) hn sB (pre.length + I.depthBound + 1) I.gates.length hokB hihB
      (hPB.trans (by omega)) hGa
  have h16 : ∀ c : Reg, Scr 64 16 c → ∀ q, (FS q ∨ q = c) → Scr 64 16 q := by
    rintro c hc q (h | rfl)
    · exact scr_mono (FS_12 q h) (by norm_num)
    · exact hc
  subst hsA
  exact ⟨sC, _, .seq (.op _ _) (.seq (.op _ _) (.seq heB heC)), hGC,
    (hFA.trans (hFB.mono (h16 rZ (by decide)))).trans (hFC.mono (h16 rG (by decide))),
    hokC, hihC, by omega⟩

/-! ### The children, and one cell -/

/-- The contract of the level-bit child. -/
def LBOK (P : Prog NR) (c k : ℕ) : Prop :=
  ∀ (pre : List Bool) (I : Instance), I.Valid →
    ∀ (b L w : ℕ), 1 ≤ b →
      ∀ (sl j g : ℕ) (mode : Bool) (X : Finset (Fin (2 ^ (b + 1) - 1)))
        (σ : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (hg : g < I.gates.length),
        1 ≤ sl → sl ≤ L → 1 ≤ j → j ≤ b + 1 → InLevel j X →
        ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
          CoreState pre I b L w c s →
          s.reg (CatalyticMatching.Impl.rg 4) = sl →
          s.reg (CatalyticMatching.Impl.rg 5) = j →
          s.reg (CatalyticMatching.Impl.rg 64) = g →
          s.reg (CatalyticMatching.Impl.rg 65) = Nat.ofDigits (2 ^ (b + 1)) (endCuts X) →
          s.reg (CatalyticMatching.Impl.rg 66) =
            Nat.ofDigits (2 ^ b) ((endCuts X).map fun c =>
              stateNum b (σ ⟨min c (2 ^ (b + 1) - 1), by omega⟩)) →
          s.reg (CatalyticMatching.Impl.rg 67) = (if mode then 1 else 0) →
          CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
            (fun s' =>
              s'.reg (CatalyticMatching.Impl.rg 68) =
                (if levelOp (wordMatrix I.gates I.input b g) (ordAlg b) j
                    (((memOf (Layout.mk I.gates.length b L) s.cat).bank sl (j - 1)).2 ⟨g, hg⟩)
                    (if mode then ((memOf (Layout.mk I.gates.length b L) s.cat).buf sl).1
                      else 0) X σ = 1 then 1 else 0) ∧
              (∀ r : CatalyticMatching.Impl.Reg, r.val < 96 → r.val ≠ 68 →
                s'.reg r = s.reg r) ∧
              s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
            (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k)

/-- The contract of the code-check child. -/
def CCOK (P : Prog NR) (c k : ℕ) : Prop :=
  ∀ (pre : List Bool) (I : Instance), I.Valid →
    ∀ (b L w : ℕ), 1 ≤ b →
      ∀ (j e : ℕ), j ≤ b + 1 → e < (2 ^ (b + 1) - 1 + 1) ^ 128 →
        ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
          CoreState pre I b L w c s →
          s.reg (CatalyticMatching.Impl.rg 5) = j →
          s.reg (CatalyticMatching.Impl.rg 65) = e →
          CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
            (fun s' =>
              s'.reg (CatalyticMatching.Impl.rg 69) =
                (if ((Nat.digits (2 ^ (b + 1) - 1 + 1) e).length % 2 = 0 ∧
                    (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ≤ 128 ∧
                    (Nat.digits (2 ^ (b + 1) - 1 + 1) e).Pairwise (· < ·) ∧
                    (∑ c ∈ Finset.range (2 ^ (b + 1) - 1 + 1),
                      if (((Nat.digits (2 ^ (b + 1) - 1 + 1) e).filter (· ≤ c)).length % 2 = 1 ∧
                        c < 2 ^ (b + 1) - 1) then 1 else 0) = 2 ^ j - 1) then 1 else 0) ∧
              s'.reg (CatalyticMatching.Impl.rg 70) =
                (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ∧
              (∀ q : CatalyticMatching.Impl.Reg, q.val < 96 → q.val ≠ 69 → q.val ≠ 70 →
                s'.reg q = s.reg q) ∧
              s'.cat = s.cat ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
            (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k)

theorem lb_ok : ∃ P c k, LBOK P c k := l1_level_bit

theorem cc_ok : ∃ P c k, CCOK P c k := l1_code_check

section calls

variable {pre : List Bool} {I : Instance} {b L c : ℕ}

theorem lb_call {PL : Prog NR} {cL kL : ℕ} (hL : LBOK PL cL kL) (hV : I.Valid) (hb : 1 ≤ b)
    (hcL : cL ≤ c) {sl j g : ℕ} (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b + 1)
    (hg : g < I.gates.length) (X0 : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ0 : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (hX0 : InLevel j X0) (s : St NR)
    (hcs : CoreState pre I b L w c s) (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (h64 : s.reg (rg 64) = g) (h65 : s.reg (rg 65) = code b X0)
    (h66 : s.reg (rg 66) = stc b X0 σ0) (mode : Bool)
    (h67 : s.reg (rg 67) = if mode then 1 else 0) :
    Terminates (pre ++ I.encode) w PL s
      (fun s' =>
        (∀ X σ, InLevel j X → code b X = code b X0 → stc b X σ = stc b X0 σ0 →
          s'.reg (rg 68) = if lvBit I b L s.cat sl j g mode X σ then 1 else 0) ∧
        FrV (fun v => v = 68) s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
        CoreState pre I b L w c s')
      (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL) := by
  obtain ⟨s', t, he, ⟨-, hfr, hcat, hout, hcs'⟩, ht⟩ :=
    hL pre I hV b L w hb sl j g mode X0 σ0 hg hsl hslL hj hjb hX0 s (cs_mono hcs hcL) h4 h5 h64
      h65 h66 h67
  refine ⟨s', t, he, ⟨fun X σ hX hcX hsX => ?_, hfr, hcat, hout, cs_up hcs' hcs⟩, ht⟩
  obtain ⟨s'', t'', he', ⟨h68', -⟩, -⟩ :=
    hL pre I hV b L w hb sl j g mode X σ hg hsl hslL hj hjb hX s (cs_mono hcs hcL) h4 h5 h64
      (h65.trans hcX.symm) (h66.trans hsX.symm) h67
  obtain ⟨rfl, -⟩ := Exec.det he he'
  rw [h68', lvBit, dif_pos hg]
  simp

theorem cc_call {PC : Prog NR} {cC kC : ℕ} (hC : CCOK PC cC kC) (hV : I.Valid) (hb : 1 ≤ b)
    (hcC : cC ≤ c) {j e : ℕ} (hjb : j ≤ b + 1) (he : e < EE b) (s : St NR)
    (hcs : CoreState pre I b L w c s) (h5 : s.reg (rg 5) = j) (h65 : s.reg (rg 65) = e) :
    Terminates (pre ++ I.encode) w PC s
      (fun s' =>
        (CCond b j e → s'.reg (rg 69) = 1) ∧ (¬ CCond b j e → s'.reg (rg 69) = 0) ∧
        s'.reg (rg 70) = (Nat.digits (2 ^ (b + 1) - 1 + 1) e).length ∧
        FrV (fun v => v = 69 ∨ v = 70) s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
        CoreState pre I b L w c s')
      (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kC) := by
  obtain ⟨s', t, hex, ⟨h69, h70, hfr, hcat, hout, hcs'⟩, ht⟩ :=
    hC pre I hV b L w hb j e hjb (by rw [two_pow_succ_sub]; exact he) s (cs_mono hcs hcC) h5 h65
  refine ⟨s', t, hex, ⟨fun hc => h69.trans (if_pos hc), fun hc => h69.trans (if_neg hc), h70,
    fun r hr hS => hfr r hr (fun e => hS (Or.inl e)) (fun e => hS (Or.inr e)), hcat, hout,
    cs_up hcs' hcs⟩, ht⟩

end calls

/-- Flip the catalytic cell whose address is in `rAddr`. -/
def flipAt : Prog NR :=
  .seq catHome (.seq (.op (.mov rT rAddr)) (.seq (catFwd rT)
    (.ite (.catSym (some true)) (.op (.catW false)) (.op (.catW true)))))

theorem flipAt_spec (s : St NR) (a : ℕ) (ha : s.reg rAddr = a) (hlen : a < s.cat.length) :
    Terminates x w flipAt s
      (fun s' => s'.cat = s.cat.set a (!(s.cat.getD a false)) ∧ s'.ch = a ∧ s'.ih = s.ih ∧
        s'.out = s.out ∧ (∀ q, q ≠ rT → s'.reg q = s.reg q))
      (2 * s.ch + 3 * a + 5) := by
  have h1 := exec_catHome (x := x) (w := w) s.ch s rfl
  obtain ⟨s1, hs1⟩ : ∃ s1 : St NR, s1 = { s with ch := 0 } := ⟨_, rfl⟩
  rw [← hs1] at h1
  obtain ⟨s2, hs2⟩ : ∃ s2 : St NR, s2 = setReg s1 rT (s1.reg rAddr) := ⟨_, rfl⟩
  have h2 : Exec x w (.op (.mov rT rAddr)) s1 s2 1 := by rw [hs2]; exact .op _ _
  have hT2 : s2.reg rT = a := by rw [hs2, setReg_reg_self, hs1]; exact ha
  have hch2 : s2.ch = 0 := by rw [hs2, hs1]; rfl
  have hcat2 : s2.cat = s.cat := by rw [hs2, hs1]; rfl
  have h3 := exec_catFwd (x := x) (w := w) rT a s2 hT2 (by rw [hch2, hcat2]; omega)
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = { setReg s2 rT 0 with ch := s2.ch + a } := ⟨_, rfl⟩
  rw [← hs3] at h3
  have hch3 : s3.ch = a := by
    rw [hs3]; show s2.ch + a = a; rw [hch2, Nat.zero_add]
  have hcat3 : s3.cat = s.cat := by rw [hs3]; exact hcat2
  have hih3 : s3.ih = s.ih := by rw [hs3, hs2, hs1]; rfl
  have hout3 : s3.out = s.out := by rw [hs3, hs2, hs1]; rfl
  have hreg3 : ∀ q, q ≠ rT → s3.reg q = s.reg q := by
    intro q hq
    rw [hs3]
    show (setReg s2 rT 0).reg q = _
    rw [setReg_reg_ne _ _ hq, hs2, setReg_reg_ne _ _ hq, hs1]
  have hget : s.cat.getD a false = s.cat[a] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  rcases Bool.eq_false_or_eq_true (s.cat[a]) with hv | hv
  · have c : Cond.eval x (.catSym (some true)) s3 = true := by
      simp [Cond.eval, hch3, hcat3, List.getElem?_eq_getElem hlen, hv]
    refine ⟨_, _, .seq h1 (.seq h2 (.seq h3 (.iteT c (.op (.catW false) s3)))),
      ⟨?_, hch3, hih3, hout3, hreg3⟩, by omega⟩
    show s3.cat.set s3.ch false = _
    rw [hch3, hcat3, hget, hv]; rfl
  · have c : Cond.eval x (.catSym (some true)) s3 = false := by
      simp [Cond.eval, hch3, hcat3, List.getElem?_eq_getElem hlen, hv]
    refine ⟨_, _, .seq h1 (.seq h2 (.seq h3 (.iteF c (.op (.catW true) s3)))),
      ⟨?_, hch3, hih3, hout3, hreg3⟩, by omega⟩
    show s3.cat.set s3.ch true = _
    rw [hch3, hcat3, hget, hv]; rfl

theorem fin_spec (s : St NR) (a : ℕ) (ha : s.reg rAddr = a) (hlen : a < s.cat.length) :
    Terminates x w (.ite (.odd rAcc) flipAt .skip) s
      (fun s' => s'.cat = s.cat.set a (xor (s.cat.getD a false) (decide (s.reg rAcc % 2 = 1))) ∧
        (s'.ch = a ∨ s'.ch = s.ch) ∧ s'.ih = s.ih ∧ s'.out = s.out ∧
        (∀ q, q ≠ rT → s'.reg q = s.reg q))
      (2 * s.ch + 3 * a + 6) := by
  by_cases hodd : s.reg rAcc % 2 = 1
  · have hc : Cond.eval x (.odd rAcc) s = true := by simp [Cond.eval, hodd]
    obtain ⟨s', t, he, ⟨h1, h2, h3, h4, h5⟩, ht⟩ := flipAt_spec (x := x) (w := w) s a ha hlen
    refine ⟨s', t + 1, .iteT hc he, ⟨?_, Or.inl h2, h3, h4, h5⟩, by omega⟩
    rw [h1, decide_eq_true hodd, Bool.xor_true]
  · have hc : Cond.eval x (.odd rAcc) s = false := by simp [Cond.eval, hodd]
    refine ⟨s, 0 + 1, .iteF hc (.skip s), ⟨?_, Or.inr rfl, rfl, rfl, fun _ _ => rfl⟩, by omega⟩
    have hget : s.cat.getD a false = s.cat[a] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    rw [decide_eq_false hodd, Bool.xor_false, hget, List.set_getElem_self]

/-- Compute the bit of the current `(g, X, σ)` and xor it into the cell at address `rAddr`. -/
def cellStep (PL : Prog NR) : Prog NR :=
  .seq (.op (.clr (rg 67))) (.seq (.op (.inc (rg 67))) (.seq PL (.seq (.op (.mov rAcc (rg 68)))
    (.seq (.ite (.zero (rg 6))
        (.seq (.op (.clr (rg 67))) (.seq PL (.op (.add rAcc (rg 68))))) .skip)
      (.ite (.odd rAcc) flipAt .skip)))))

theorem cellStep_spec {PL : Prog NR} {cL kL : ℕ} (hL : LBOK PL cL kL) {pre : List Bool}
    {I : Instance} (hV : I.Valid) {b L c : ℕ} (hb : 1 ≤ b) (hcL : cL ≤ c) {sl j g : ℕ}
    (post : Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b + 1)
    (hg : g < I.gates.length) (X0 : Finset (Fin (2 ^ (b + 1) - 1)))
    (σ0 : CutStates (2 ^ (b + 1) - 1) (2 ^ b)) (hX0 : InLevel j X0)
    (s : St NR) (hcs : CoreState pre I b L w c s)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (h6 : s.reg (rg 6) = if post then 1 else 0)
    (h64 : s.reg (rg 64) = g) (h65 : s.reg (rg 65) = code b X0)
    (h66 : s.reg (rg 66) = stc b X0 σ0)
    (a : ℕ) (ha : s.reg rAddr = a) (hasz : a < (Layout.mk I.gates.length b L).size)
    (hw2 : 2 < 2 ^ w) :
    Terminates (pre ++ I.encode) w (cellStep PL) s
      (fun s' =>
        (∃ βc : Bool, (∀ X σ, InLevel j X → code b X = code b X0 → stc b X σ = stc b X0 σ0 →
            betaBit I b L s.cat sl j post g X σ = βc) ∧
          s'.cat = s.cat.set a (xor (s.cat.getD a false) βc)) ∧
        FrV Scell s s' ∧ s'.out = s.out ∧ CoreState pre I b L w c s')
      (2 * ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL +
        5 * (Layout.mk I.gates.length b L).size + 20) := by
  have hok := hcs.1
  obtain ⟨s1, he1, hv1, hF1⟩ := st_clr (x := pre ++ I.encode) (w := w) (rg 67) s
  obtain ⟨s2, he2, hv2, hF2⟩ := st_inc (x := pre ++ I.encode) (w := w) (rg 67) s1 (by
    rw [hv1]; omega)
  have hF12 := hF1.trans hF2
  have hok2 : RegOK w s2 := he2.regOK (he1.regOK hok)
  have hcs2 : CoreState pre I b L w c s2 := cs_frA hcs hF12 (by rintro q rfl; decide) hok2
  have r2 : ∀ q : Reg, q ≠ rg 67 → s2.reg q = s.reg q := fun q hq => hF12.1 q hq
  obtain ⟨s3, t3, he3, ⟨h68, hfr3, hcat3, hout3, hcs3⟩, ht3⟩ :=
    lb_call hL hV hb hcL hsl hslL hj hjb hg X0 σ0 hX0 s2 hcs2
      ((r2 _ (by decide)).trans h4) ((r2 _ (by decide)).trans h5) ((r2 _ (by decide)).trans h64)
      ((r2 _ (by decide)).trans h65) ((r2 _ (by decide)).trans h66) true (by rw [hv2, hv1]; rfl)
  obtain ⟨s4, he4, hv4, hF4⟩ := st_mov (x := pre ++ I.encode) (w := w) rAcc (rg 68) s3
  have hok4 : RegOK w s4 := he4.regOK hcs3.1
  have hcs4 : CoreState pre I b L w c s4 := cs_frA hcs3 hF4 (by rintro q rfl; decide) hok4
  have hcat4 : s4.cat = s.cat := by rw [hF4.2.1, hcat3, hF12.2.1]
  have hout4 : s4.out = s.out := by rw [hF4.2.2.1, hout3, hF12.2.2.1]
  have hfr4 : FrV Scell s s4 := by
    intro r hr hS
    rw [hF4.1 r (fun e => hS (by rw [e]; decide)), hfr3 r hr (fun e => hS (by rw [e]; decide)),
      r2 r (fun e => hS (by rw [e]; decide))]
  generalize hB : ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL = B at *
  have hmid : ∃ s7 t7, Exec (pre ++ I.encode) w (.ite (.zero (rg 6))
        (.seq (.op (.clr (rg 67))) (.seq PL (.op (.add rAcc (rg 68))))) .skip) s4 s7 t7 ∧
      t7 ≤ B + 3 ∧ CoreState pre I b L w c s7 ∧ s7.cat = s.cat ∧ s7.out = s.out ∧
      FrV Scell s s7 ∧
      (∀ X σ, InLevel j X → code b X = code b X0 → stc b X σ = stc b X0 σ0 →
        betaBit I b L s.cat sl j post g X σ = decide (s7.reg rAcc % 2 = 1)) := by
    cases post with
    | true =>
      have hc : Cond.eval (pre ++ I.encode) (.zero (rg 6)) s4 = false := by
        have h61 : s4.reg (rg 6) = 1 := by rw [hfr4 _ (by decide) (by decide), h6]; rfl
        simp [Cond.eval, h61]
      refine ⟨s4, 0 + 1, .iteF hc (.skip s4), by omega, hcs4, hcat4, hout4, hfr4,
        fun X σ hX hc1 hc2 => ?_⟩
      have e1 := h68 X σ hX hc1 hc2
      rw [hF12.2.1] at e1
      unfold betaBit
      rw [hv4, e1]
      generalize lvBit I b L s.cat sl j g true X σ = l1
      cases l1 <;> rfl
    | false =>
      have hc : Cond.eval (pre ++ I.encode) (.zero (rg 6)) s4 = true := by
        have h60 : s4.reg (rg 6) = 0 := by rw [hfr4 _ (by decide) (by decide), h6]; rfl
        simp [Cond.eval, h60]
      obtain ⟨s5, he5, hv5, hF5⟩ := st_clr (x := pre ++ I.encode) (w := w) (rg 67) s4
      have hcs5 : CoreState pre I b L w c s5 :=
        cs_frA hcs4 hF5 (by rintro q rfl; decide) (he5.regOK hok4)
      have r5 : ∀ q : Reg, q.val < 96 → ¬ Scell q.val → s5.reg q = s.reg q := fun q h1 h2 => by
        rw [hF5.1 q (fun e => h2 (by rw [e]; decide)), hfr4 q h1 h2]
      obtain ⟨s6, t6, he6, ⟨h68', hfr6, hcat6, hout6, hcs6⟩, ht6⟩ :=
        lb_call hL hV hb hcL hsl hslL hj hjb hg X0 σ0 hX0 s5 hcs5
          ((r5 _ (by decide) (by decide)).trans h4) ((r5 _ (by decide) (by decide)).trans h5)
          ((r5 _ (by decide) (by decide)).trans h64) ((r5 _ (by decide) (by decide)).trans h65)
          ((r5 _ (by decide) (by decide)).trans h66) false (by rw [hv5]; rfl)
      rw [hB] at ht6
      have hacc6 : s6.reg rAcc = s3.reg (rg 68) := by
        rw [hfr6 _ (by decide) (by decide), hF5.1 _ (by decide), hv4]
      have hb1 : s3.reg (rg 68) ≤ 1 := by
        rw [h68 X0 σ0 hX0 rfl rfl]; split_ifs <;> omega
      have hb0 : s6.reg (rg 68) ≤ 1 := by
        rw [h68' X0 σ0 hX0 rfl rfl]; split_ifs <;> omega
      obtain ⟨s7, he7, hv7, hF7⟩ := st_add (x := pre ++ I.encode) (w := w) rAcc (rg 68) s6 (by
        rw [hacc6]; omega)
      have hcs7 : CoreState pre I b L w c s7 :=
        cs_frA hcs6 hF7 (by rintro q rfl; decide) (he7.regOK hcs6.1)
      refine ⟨s7, (1 + (t6 + 1)) + 1, .iteT hc (.seq he5 (.seq he6 he7)), by omega, hcs7, ?_, ?_,
        ?_, fun X σ hX hc1 hc2 => ?_⟩
      · rw [hF7.2.1, hcat6, hF5.2.1, hcat4]
      · rw [hF7.2.2.1, hout6, hF5.2.2.1, hout4]
      · intro r hr hS
        rw [hF7.1 r (fun e => hS (by rw [e]; decide)),
          hfr6 r hr (fun e => hS (by rw [e]; decide)), r5 r hr hS]
      · have e1 := h68 X σ hX hc1 hc2
        have e0 := h68' X σ hX hc1 hc2
        rw [hF12.2.1] at e1
        rw [hF5.2.1, hcat4] at e0
        unfold betaBit
        rw [hv7, hacc6, e1, e0]
        generalize lvBit I b L s.cat sl j g true X σ = l1
        generalize lvBit I b L s.cat sl j g false X σ = l0
        cases l1 <;> cases l0 <;> rfl
  obtain ⟨s7, t7, he7, ht7, hcs7, hcat7, hout7, hfr7, hβ⟩ := hmid
  obtain ⟨s8, t8, he8, ⟨hcat8, hch8, hih8, hout8, hreg8⟩, ht8⟩ :=
    fin_spec (x := pre ++ I.encode) (w := w) s7 a ((hfr7 _ (by decide) (by decide)).trans ha) (by
      rw [hcat7]; exact lt_of_lt_of_le hasz hcs.2.2.2.2.2.2.2.1)
  have hfr8 : FrV Scell s s8 := fun r hr hS => by
    rw [hreg8 r (fun e => hS (by rw [e]; decide)), hfr7 r hr hS]
  have hex : Exec (pre ++ I.encode) w (cellStep PL) s s8 (1 + (1 + (t3 + (1 + (t7 + t8))))) :=
    .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he7 he8))))
  refine ⟨s8, _, hex, ⟨⟨decide (s7.reg rAcc % 2 = 1), hβ, by rw [hcat8, hcat7]⟩, hfr8,
    by rw [hout8, hout7], ?_⟩, ?_⟩
  · refine cs_frame hcs (hex.regOK hok) (fun q hq => hfr8 q (by omega) (by
        show ¬ Scell q.val
        unfold Scell
        omega)) (by rw [hih8]; exact hcs7.2.2.2.2.2.1) ?_ (by
        rw [hcat8, List.length_set, hcat7])
    rcases hch8 with h | h
    · rw [h]; exact hasz.le
    · rw [h]; exact hcs7.2.2.2.2.2.2.1
  · have hch7 := hcs7.2.2.2.2.2.2.1
    omega


/-! ### Frontier jumps -/

theorem WW_pos (b : ℕ) : 0 < WW b := by unfold WW; positivity

theorem EE_pos (b : ℕ) : 0 < EE b := by unfold EE; positivity

theorem addr_g_le {G b L sl j g g' : ℕ} (h : g ≤ g') :
    addr G b L sl j g 0 0 ≤ addr G b L sl j g' 0 0 := by
  unfold addr
  have := Nat.mul_le_mul_right (EE b * WW b) h
  omega

theorem addr_e_le {G b L sl j g e : ℕ} (hg : g < G) (he : e < EE b) :
    addr G b L sl j g (e + 1) 0 ≤ addr G b L sl j G 0 0 := by
  have hW := WW_pos b
  have h := addr_lt (G := G) (L := L) (sl := sl) (j := j) hg he (show WW b - 1 < WW b by omega)
  rw [addr_e]
  rw [addr_k] at h
  omega

theorem jump_invalid {I : Instance} {b L : ℕ} {c0 : List Bool} {sl j : ℕ} {post : Bool}
    {g e : ℕ} (hb : 1 ≤ b) (he : e < EE b) (hc : ¬ CCond b j e) :
    ∀ a, addr I.gates.length b L sl j g e 0 ≤ a → a < addr I.gates.length b L sl j g (e + 1) 0 →
      ¬ ∃ β, TInt I b L c0 sl j post a β := by
  rintro a h1 h2 ⟨β, hT⟩
  rw [addr_e] at h2
  have ha : a = addr I.gates.length b L sl j g e (a - addr I.gates.length b L sl j g e 0) := by
    rw [addr_k]; omega
  rw [ha] at hT
  obtain ⟨X, σ, hX, hcX, -, -⟩ := TInt_at hb he (by omega) hT
  exact hc ((code_iff b j e).1 ⟨X, hX, hcX⟩)

theorem jump_valid {I : Instance} {b L : ℕ} {c0 : List Bool} {sl j : ℕ} {post : Bool}
    {g : ℕ} (hb : 1 ≤ b) {X0 : Finset (Fin (2 ^ (b + 1) - 1))} (hX0 : InLevel j X0) :
    ∀ a, addr I.gates.length b L sl j g (code b X0) ((2 ^ b) ^ (endCuts X0).length) ≤ a →
      a < addr I.gates.length b L sl j g (code b X0 + 1) 0 →
      ¬ ∃ β, TInt I b L c0 sl j post a β := by
  rintro a h1 h2 ⟨β, hT⟩
  rw [addr_e] at h2
  rw [addr_k] at h1
  have ha : a = addr I.gates.length b L sl j g (code b X0)
      (a - addr I.gates.length b L sl j g (code b X0) 0) := by
    rw [addr_k]; omega
  rw [ha] at hT
  obtain ⟨X, σ, hX, hcX, hsX, -⟩ := TInt_at hb (code_lt hX0) (by omega) hT
  have hlen : endCuts X = endCuts X0 := by
    rw [← digits_code b X, ← digits_code b X0, hcX]
  have h3 := stc_lt hb X σ
  rw [hlen, hsX] at h3
  omega

/-! ### Time bounds of the loops -/

def tCell (B S : ℕ) : ℕ := 2 * B + 5 * S + 20
def tSc (b B S : ℕ) : ℕ := (WW b + 1) * (tCell B S + 4)
def tMk (b : ℕ) : ℕ := 3 * 128 + 3 * (128 * b) + 11
def tEb (b B C S : ℕ) : ℕ := C + (tMk b + tSc b B S + 3)
def tE (b B C S : ℕ) : ℕ := (EE b + 1) * (tEb b B C S + 2)
def tG (G b B C S : ℕ) : ℕ := (G + 1) * (tE b B C S + 5)

/-! ### The loop over state codes -/

def scBody (PL : Prog NR) : Prog NR :=
  .seq (.op (.mov rAddr rAE)) (.seq (.op (.add rAddr (rg 66))) (cellStep PL))

theorem scLoop_spec {PL : Prog NR} {cL kL : ℕ} (hL : LBOK PL cL kL) {pre : List Bool}
    {I : Instance} (hV : I.Valid) {b L c : ℕ} (hb : 1 ≤ b) (hcL : cL ≤ c) {sl j g : ℕ}
    (post : Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b)
    (c0 : List Bool) (hg : g < I.gates.length) (X0 : Finset (Fin (2 ^ (b + 1) - 1)))
    (hX0 : InLevel j X0) (s : St NR) (hcs : CoreState pre I b L w c s)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (h6 : s.reg (rg 6) = if post then 1 else 0)
    (h64 : s.reg (rg 64) = g) (h65 : s.reg (rg 65) = code b X0)
    (hAE : s.reg rAE = addr I.gates.length b L sl j g (code b X0) 0)
    (hWl : s.reg rWl = (2 ^ b) ^ (endCuts X0).length) (h66 : s.reg (rg 66) = 0)
    (hinv : Inv c0 s.cat (TInt I b L c0 sl j post)
      (addr I.gates.length b L sl j g (code b X0) 0))
    (hszw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hw2 : 2 < 2 ^ w) :
    Terminates (pre ++ I.encode) w (forUp (rg 66) rWl (scBody PL)) s
      (fun s' => CoreState pre I b L w c s' ∧ FrV Ssc s s' ∧ s'.out = s.out ∧
        Inv c0 s'.cat (TInt I b L c0 sl j post)
          (addr I.gates.length b L sl j g (code b X0) ((2 ^ b) ^ (endCuts X0).length)))
      (tSc b (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL)
        (Layout.mk I.gates.length b L).size) := by
  have hNW : (2 ^ b) ^ (endCuts X0).length ≤ WW b :=
    Nat.pow_le_pow_right (by positivity) (endCuts_len_le hX0)
  have hNpos : 0 < (2 ^ b) ^ (endCuts X0).length := by positivity
  have he0 : code b X0 < EE b := code_lt hX0
  have hsz : addr I.gates.length b L sl j I.gates.length 0 0 ≤
      (Layout.mk I.gates.length b L).size := addr_le_size hsl hslL hj hjb
  have hNw : (2 ^ b) ^ (endCuts X0).length < 2 ^ w := by
    have h := addr_lt (G := I.gates.length) (L := L) (sl := sl) (j := j) hg he0
      (show (2 ^ b) ^ (endCuts X0).length - 1 < WW b by omega)
    rw [addr_k] at h
    omega
  generalize hN : (2 ^ b) ^ (endCuts X0).length = N at *
  generalize hB : ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL = B at *
  have hloop := forUp' (x := pre ++ I.encode) (w := w) (i := rg 66) (n := rWl)
    (body := scBody PL)
    (fun k s' => CoreState pre I b L w c s' ∧ FrV Ssc s s' ∧ s'.out = s.out ∧
      Inv c0 s'.cat (TInt I b L c0 sl j post) (addr I.gates.length b L sl j g (code b X0) k))
    N (tCell B (Layout.mk I.gates.length b L).size + 2) hNw (by decide)
    (by
      rintro k s' hk ⟨hcs', hfr', hout', hinv'⟩ hik hnk
      have hkW : k < WW b := lt_of_lt_of_le hk hNW
      have halt := addr_lt (G := I.gates.length) (L := L) (sl := sl) (j := j) hg he0 hkW
      have hAE' : s'.reg rAE = addr I.gates.length b L sl j g (code b X0) 0 :=
        (hfr' _ (by decide) (by decide)).trans hAE
      obtain ⟨s1, he1, hv1, hF1⟩ := st_mov (x := pre ++ I.encode) (w := w) rAddr rAE s'
      obtain ⟨s2, he2, hv2, hF2⟩ := st_add (x := pre ++ I.encode) (w := w) rAddr (rg 66) s1 (by
        rw [hv1, hAE', hF1.1 _ (by decide), hik, ← addr_k]; omega)
      have hF12 := hF1.trans hF2
      have ha2 : s2.reg rAddr = addr I.gates.length b L sl j g (code b X0) k := by
        rw [hv2, hv1, hAE', hF1.1 _ (by decide), hik, ← addr_k]
      have hcs2 : CoreState pre I b L w c s2 :=
        cs_frA hcs' hF12 (by rintro q rfl; decide) (he2.regOK (he1.regOK hcs'.1))
      have r2 : ∀ q : Reg, q.val < 96 → ¬ Ssc q.val → s2.reg q = s.reg q := fun q h1 h2 => by
        rw [hF12.1 q (fun e => h2 (by rw [e]; decide)), hfr' q h1 h2]
      obtain ⟨σk, hσk⟩ := exists_sigma b X0 k (by rw [hN]; exact hk)
      obtain ⟨s3, t3, he3, ⟨⟨βc, hβ, hcat3⟩, hfr3, hout3, hcs3⟩, ht3⟩ :=
        cellStep_spec hL hV hb hcL post hsl hslL hj (by omega) hg X0 σk hX0 s2 hcs2
          ((r2 _ (by decide) (by decide)).trans h4) ((r2 _ (by decide) (by decide)).trans h5)
          ((r2 _ (by decide) (by decide)).trans h6) ((r2 _ (by decide) (by decide)).trans h64)
          ((r2 _ (by decide) (by decide)).trans h65)
          (by rw [hF12.1 _ (by decide), hik, hσk]) _ ha2 (lt_of_lt_of_le halt hsz) hw2
      rw [hB] at ht3
      have hcat2 : s2.cat = s'.cat := hF12.2.1
      have hst := stable_int (post := post) hb hsl hj hjb (inv_same hinv')
      have hinv3 : Inv c0 s3.cat (TInt I b L c0 sl j post)
          (addr I.gates.length b L sl j g (code b X0) (k + 1)) := by
        rw [hcat3, hcat2, ← addr_succ]
        refine inv_step βc hinv'
          (lt_of_lt_of_le (lt_of_lt_of_le halt hsz) hcs'.2.2.2.2.2.2.2.1) (fun β hT => ?_)
          ⟨_, g, X0, σk, hg, hX0, by rw [hσk], rfl⟩
        obtain ⟨X, σ, hX, hcX, hsX, rfl⟩ := TInt_at hb he0 hkW hT
        rw [← hβ X σ hX hcX (hsX.trans hσk.symm), hcat2]
        exact (betaBit_congr I b L s'.cat c0 sl j post g X σ hst.1 hst.2).symm
      refine ⟨s3, 1 + (1 + t3), .seq he1 (.seq he2 he3), ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by
        unfold tCell at *; omega⟩
      · exact cs_frA hcs3 ((FrA.refl (fun q => q = rg 66) s3).set rfl _)
          (by rintro q rfl; decide) (hcs3.1.setReg (by omega))
      · exact ((hfr'.trans ((hF12.toV (by rintro q rfl; decide)).trans
          (hfr3.mono Scell_Ssc))).set (by decide) _)
      · show s3.out = s.out
        rw [hout3, hF12.2.2.1, hout']
      · exact hinv3
      · rw [hfr3 _ (by decide) (by decide), hF12.1 _ (by decide), hik]
      · rw [hfr3 _ (by decide) (by decide), hF12.1 _ (by decide), hnk])
    s ⟨hcs, FrV.refl _ _, rfl, hinv⟩ h66 hWl
  obtain ⟨s', t, he, ⟨⟨h1, h2, h3, h4'⟩, -, -⟩, ht⟩ := hloop
  refine ⟨s', t, he, ⟨h1, h2, h3, h4'⟩, le_trans ht ?_⟩
  unfold tSc
  exact Nat.mul_le_mul (by omega) (by omega)

/-! ### The loop over set codes -/

/-- `rWl := W ^ len` for `len` in register 70. -/
def mkWl : Prog NR :=
  .seq (.op (.clr rT2)) (.seq (addTimes rT2 rT (rg 1) (rg 70)) (pow2 rWl rT2))

theorem mkWl_spec (s : St NR) (b len : ℕ) (h1 : s.reg (rg 1) = b) (h70 : s.reg (rg 70) = len)
    (hlen : len ≤ 128) (hw : 2 ^ (128 * b) < 2 ^ w) :
    Terminates x w mkWl s
      (fun s' => s'.reg rWl = (2 ^ b) ^ len ∧
        FrA (fun q => q = rWl ∨ q = rT ∨ q = rT2) s s') (tMk b) := by
  have hlb : len * b ≤ 128 * b := Nat.mul_le_mul_right b hlen
  have hpw : 2 ^ (len * b) < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hlb) hw
  have hlt : len * b < 2 ^ w := lt_trans Nat.lt_two_pow_self hpw
  obtain ⟨s1, he1, hv1, hF1⟩ := st_clr (x := x) (w := w) rT2 s
  obtain ⟨s2, t2, he2, ⟨hv2, hF2⟩, ht2⟩ := addTimes_spec (x := x) (w := w) rT2 rT (rg 1) (rg 70)
    (by decide) (by decide) (by decide) s1 0 b len hv1
    (by rw [hF1.1 _ (by decide), h1]) (by rw [hF1.1 _ (by decide), h70])
    (by rw [Nat.zero_add]; exact hlt)
  obtain ⟨s3, t3, he3, ⟨hv3, hF3⟩, ht3⟩ := pow2_spec (x := x) (w := w) rWl rT2 (by decide)
    (by decide) s2 (0 + len * b) hv2 (by rw [Nat.zero_add]; exact hpw)
  refine ⟨s3, 1 + (t2 + t3), .seq he1 (.seq he2 he3), ⟨?_, ?_⟩, ?_⟩
  · rw [hv3, Nat.zero_add, Nat.mul_comm, pow_mul]
  · refine ((hF1.mono ?_).trans (hF2.mono ?_)).trans (hF3.mono ?_)
    · rintro q rfl; exact Or.inr (Or.inr rfl)
    · rintro q (rfl | rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rintro q (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · unfold tMk
    omega

abbrev Smid (v : ℕ) : Prop := (66 ≤ v ∧ v ≤ 68) ∨ 85 ≤ v

theorem Ssc_Smid : ∀ v, Ssc v → Smid v := fun v h => by unfold Ssc at h; unfold Smid; omega
theorem Smid_Se : ∀ v, Smid v → Se v := fun v h => by unfold Smid at h; unfold Se; omega

def eBody (PL PC : Prog NR) : Prog NR :=
  .seq PC (.seq (.ite (.zero (rg 69)) .skip
      (.seq mkWl (.seq (.op (.clr (rg 66))) (forUp (rg 66) rWl (scBody PL)))))
    (.op (.add rAE rWp)))

theorem eLoop_spec {PL PC : Prog NR} {cL kL cC kC : ℕ} (hL : LBOK PL cL kL)
    (hC : CCOK PC cC kC) {pre : List Bool}
    {I : Instance} (hV : I.Valid) {b L c : ℕ} (hb : 1 ≤ b) (hcL : cL ≤ c) (hcC : cC ≤ c)
    {sl j g : ℕ} (post : Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b)
    (c0 : List Bool) (hg : g < I.gates.length) (s : St NR) (hcs : CoreState pre I b L w c s)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (h6 : s.reg (rg 6) = if post then 1 else 0)
    (h64 : s.reg (rg 64) = g) (hE : s.reg rE = EE b) (hWp : s.reg rWp = WW b)
    (h65 : s.reg (rg 65) = 0)
    (hAE : s.reg rAE = addr I.gates.length b L sl j g 0 0)
    (hinv : Inv c0 s.cat (TInt I b L c0 sl j post) (addr I.gates.length b L sl j g 0 0))
    (hszw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hw2 : 2 < 2 ^ w)
    (hw128 : 2 ^ (128 * b) < 2 ^ w) :
    Terminates (pre ++ I.encode) w (forUp (rg 65) rE (eBody PL PC)) s
      (fun s' => CoreState pre I b L w c s' ∧ FrV Se s s' ∧ s'.out = s.out ∧
        Inv c0 s'.cat (TInt I b L c0 sl j post) (addr I.gates.length b L sl j (g + 1) 0 0))
      (tE b (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL)
        (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kC)
        (Layout.mk I.gates.length b L).size) := by
  have hsz : addr I.gates.length b L sl j I.gates.length 0 0 ≤
      (Layout.mk I.gates.length b L).size := addr_le_size hsl hslL hj hjb
  have hEw : EE b < 2 ^ w := by
    have h := addr_e_le (L := L) (sl := sl) (j := j) hg (show EE b - 1 < EE b by
      have := EE_pos b; omega)
    have hW := WW_pos b
    have h2 : EE b - 1 + 1 = EE b := by have := EE_pos b; omega
    rw [h2] at h
    have h3 : EE b ≤ EE b * WW b := Nat.le_mul_of_pos_right _ hW
    have h4' : EE b * WW b ≤ addr I.gates.length b L sl j g (EE b) 0 := by
      unfold addr; omega
    omega
  generalize hB : ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL = B at *
  generalize hCb : ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kC = C at *
  have hloop := forUp' (x := pre ++ I.encode) (w := w) (i := rg 65) (n := rE)
    (body := eBody PL PC)
    (fun e s' => CoreState pre I b L w c s' ∧ FrV Se s s' ∧ s'.out = s.out ∧
      Inv c0 s'.cat (TInt I b L c0 sl j post) (addr I.gates.length b L sl j g e 0) ∧
      s'.reg rAE = addr I.gates.length b L sl j g e 0)
    (EE b) (tEb b B C (Layout.mk I.gates.length b L).size) hEw (by decide)
    (by
      rintro e s' he ⟨hcs', hfr', hout', hinv', hAE'⟩ hie hne
      have hale := addr_e_le (L := L) (sl := sl) (j := j) hg he
      obtain ⟨s1, t1, he1, ⟨h69a, h69b, h70, hfr1, hcat1, hout1, hcs1⟩, ht1⟩ :=
        cc_call hC hV hb hcC (by omega : j ≤ b + 1) he s' hcs'
          ((hfr' _ (by decide) (by decide)).trans h5) hie
      rw [hCb] at ht1
      have r1 : ∀ q : Reg, q.val < 96 → ¬ Se q.val → s1.reg q = s.reg q := fun q h1 h2 => by
        rw [hfr1 q h1 (fun e => h2 (by unfold Se; omega)), hfr' q h1 h2]
      have hmid : ∃ s4 t4, Exec (pre ++ I.encode) w (.ite (.zero (rg 69)) .skip
            (.seq mkWl (.seq (.op (.clr (rg 66))) (forUp (rg 66) rWl (scBody PL))))) s1 s4 t4 ∧
          t4 ≤ tMk b + tSc b B (Layout.mk I.gates.length b L).size + 2 ∧
          CoreState pre I b L w c s4 ∧ FrV Smid s1 s4 ∧ s4.out = s1.out ∧
          Inv c0 s4.cat (TInt I b L c0 sl j post)
            (addr I.gates.length b L sl j g (e + 1) 0) := by
        by_cases hc : CCond b j e
        · obtain ⟨X0, hX0, hcode⟩ := (code_iff b j e).2 hc
          have h70' : s1.reg (rg 70) = (endCuts X0).length := by
            rw [h70, ← hcode, digits_len]
          have hcond : Cond.eval (pre ++ I.encode) (.zero (rg 69)) s1 = false := by
            simp [Cond.eval, h69a hc]
          obtain ⟨s2, t2, he2, ⟨hv2, hF2⟩, ht2⟩ := mkWl_spec (x := pre ++ I.encode) (w := w) s1 b
            (endCuts X0).length ((r1 _ (by decide) (by decide)).trans hcs.2.2.1) h70'
            (endCuts_len_le hX0) hw128
          obtain ⟨s3, he3, hv3, hF3⟩ := st_clr (x := pre ++ I.encode) (w := w) (rg 66) s2
          have hF23 : FrA (fun q => q = rWl ∨ q = rT ∨ q = rT2 ∨ q = rg 66) s1 s3 :=
            (hF2.mono (by
              rintro q (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h)))).trans
            (hF3.mono (fun q h => Or.inr (Or.inr (Or.inr h))))
          have hfr13 : FrV Smid s1 s3 := hF23.toV (by
            rintro q (rfl | rfl | rfl | rfl) <;> decide)
          have hcs3 : CoreState pre I b L w c s3 := cs_frA hcs1 hF23 (by
            rintro q (rfl | rfl | rfl | rfl) <;> decide) (he3.regOK (he2.regOK hcs1.1))
          have r3 : ∀ q : Reg, q.val < 96 → ¬ Se q.val → s3.reg q = s.reg q :=
            fun q h1 h2 => by
              rw [hfr13 q h1 (fun e => h2 (Smid_Se _ e)), r1 q h1 h2]
          have hAE3 : s3.reg rAE = addr I.gates.length b L sl j g (code b X0) 0 := by
            rw [hfr13 _ (by decide) (by decide), hfr1 _ (by decide) (by decide), hAE', hcode]
          have hinv3 : Inv c0 s3.cat (TInt I b L c0 sl j post)
              (addr I.gates.length b L sl j g (code b X0) 0) := by
            rw [hF23.2.1, hcat1, hcode]; exact hinv'
          obtain ⟨s4, t4, he4, ⟨hcs4, hfr4, hout4, hinv4⟩, ht4⟩ :=
            scLoop_spec hL hV hb hcL post hsl hslL hj hjb c0 hg X0 hX0 s3 hcs3
              ((r3 _ (by decide) (by decide)).trans h4) ((r3 _ (by decide) (by decide)).trans h5)
              ((r3 _ (by decide) (by decide)).trans h6)
              ((r3 _ (by decide) (by decide)).trans h64)
              (by rw [hfr13 _ (by decide) (by decide), hfr1 _ (by decide) (by decide), hie,
                hcode])
              hAE3 (by rw [hF3.1 _ (by decide), hv2]) hv3 hinv3 hszw hw2
          rw [hB] at ht4
          refine ⟨s4, (t2 + (1 + t4)) + 1, .iteF hcond (.seq he2 (.seq he3 he4)), by omega,
            hcs4, hfr13.trans (hfr4.mono Ssc_Smid), by rw [hout4, hF23.2.2.1], ?_⟩
          have hj' := jump_valid (I := I) (L := L) (c0 := c0) (sl := sl) (post := post) (g := g)
            hb hX0
          rw [hcode] at hj'
          refine inv_jump (hcode ▸ hinv4) ?_ hj'
          rw [addr_e, addr_k (k := (2 ^ b) ^ (endCuts X0).length)]
          have := Nat.pow_le_pow_right (show 0 < 2 ^ b by positivity) (endCuts_len_le hX0)
          change (2 ^ b) ^ (endCuts X0).length ≤ WW b at this
          omega
        · have hcond : Cond.eval (pre ++ I.encode) (.zero (rg 69)) s1 = true := by
            simp [Cond.eval, h69b hc]
          refine ⟨s1, 0 + 1, .iteT hcond (.skip s1), by omega, hcs1, FrV.refl _ _, rfl, ?_⟩
          rw [hcat1]
          refine inv_jump hinv' ?_ (jump_invalid hb he hc)
          rw [addr_e]; omega
      obtain ⟨s4, t4, he4, ht4, hcs4, hfr4, hout4, hinv4⟩ := hmid
      have r4 : ∀ q : Reg, q.val < 96 → ¬ Se q.val → s4.reg q = s.reg q := fun q h1 h2 => by
        rw [hfr4 q h1 (fun e => h2 (Smid_Se _ e)), r1 q h1 h2]
      have hAE4 : s4.reg rAE = addr I.gates.length b L sl j g e 0 := by
        rw [hfr4 _ (by decide) (by decide), hfr1 _ (by decide) (by decide), hAE']
      have hWp4 : s4.reg rWp = WW b := (r4 _ (by decide) (by decide)).trans hWp
      obtain ⟨s5, he5, hv5, hF5⟩ := st_add (x := pre ++ I.encode) (w := w) rAE rWp s4 (by
        rw [hAE4, hWp4, ← addr_e]; omega)
      have hcs5 : CoreState pre I b L w c s5 :=
        cs_frA hcs4 hF5 (by rintro q rfl; decide) (he5.regOK hcs4.1)
      have hfr5 : FrV Se s s5 :=
        (hfr'.trans ((hfr1.mono (fun v h => by unfold Se; omega)).trans
          (hfr4.mono Smid_Se))).trans (hF5.toV (by rintro q rfl; decide))
      refine ⟨s5, t1 + (t4 + 1), .seq he1 (.seq he4 he5),
        ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by unfold tEb; omega⟩
      · exact cs_frA hcs5 ((FrA.refl (fun q => q = rg 65) s5).set rfl _)
          (by rintro q rfl; decide) (hcs5.1.setReg (by omega))
      · exact hfr5.set (by decide) _
      · show s5.out = s.out
        rw [hF5.2.2.1, hout4, hout1, hout']
      · show Inv c0 s5.cat _ _
        rw [hF5.2.1]; exact hinv4
      · rw [setReg_reg_ne _ _ (by decide), hv5, hAE4, hWp4, ← addr_e]
      · rw [hF5.1 _ (by decide), hfr4 _ (by decide) (by decide),
          hfr1 _ (by decide) (by decide), hie]
      · rw [hF5.1 _ (by decide), hfr4 _ (by decide) (by decide),
          hfr1 _ (by decide) (by decide), hne])
    s ⟨hcs, FrV.refl _ _, rfl, hinv, hAE⟩ h65 hE
  obtain ⟨s', t, he, ⟨⟨h1, h2, h3, h4', -⟩, -, -⟩, ht⟩ := hloop
  refine ⟨s', t, he, ⟨h1, h2, h3, ?_⟩, ht⟩
  rw [← addr_gE]; exact h4'

/-! ### The loop over gates (interior level) -/

def gBody (PL PC : Prog NR) : Prog NR :=
  .seq (.op (.mov rAE rBase)) (.seq (.op (.clr (rg 65)))
    (.seq (forUp (rg 65) rE (eBody PL PC)) (.op (.add rBase rBlk))))

theorem gLoop_spec {PL PC : Prog NR} {cL kL cC kC : ℕ} (hL : LBOK PL cL kL)
    (hC : CCOK PC cC kC) {pre : List Bool}
    {I : Instance} (hV : I.Valid) {b L c : ℕ} (hb : 1 ≤ b) (hcL : cL ≤ c) (hcC : cC ≤ c)
    {sl j : ℕ} (post : Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b)
    (c0 : List Bool) (s : St NR) (hcs : CoreState pre I b L w c s)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (h6 : s.reg (rg 6) = if post then 1 else 0)
    (hG : s.reg rG = I.gates.length) (hE : s.reg rE = EE b) (hWp : s.reg rWp = WW b)
    (hBlk : s.reg rBlk = EE b * WW b)
    (hBase : s.reg rBase = addr I.gates.length b L sl j 0 0 0) (h64 : s.reg (rg 64) = 0)
    (hinv : Inv c0 s.cat (TInt I b L c0 sl j post) (addr I.gates.length b L sl j 0 0 0))
    (hszw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hw2 : 2 < 2 ^ w)
    (hw128 : 2 ^ (128 * b) < 2 ^ w) (hGw : I.gates.length < 2 ^ w) :
    Terminates (pre ++ I.encode) w (forUp (rg 64) rG (gBody PL PC)) s
      (fun s' => CoreState pre I b L w c s' ∧ FrV Sg s s' ∧ s'.out = s.out ∧
        Inv c0 s'.cat (TInt I b L c0 sl j post)
          (addr I.gates.length b L sl j I.gates.length 0 0))
      (tG I.gates.length b (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL)
        (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kC)
        (Layout.mk I.gates.length b L).size) := by
  have hsz : addr I.gates.length b L sl j I.gates.length 0 0 ≤
      (Layout.mk I.gates.length b L).size := addr_le_size hsl hslL hj hjb
  generalize hB : ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL = B at *
  generalize hCb : ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kC = C at *
  have hloop := forUp' (x := pre ++ I.encode) (w := w) (i := rg 64) (n := rG)
    (body := gBody PL PC)
    (fun g s' => CoreState pre I b L w c s' ∧ FrV Sg s s' ∧ s'.out = s.out ∧
      Inv c0 s'.cat (TInt I b L c0 sl j post) (addr I.gates.length b L sl j g 0 0) ∧
      s'.reg rBase = addr I.gates.length b L sl j g 0 0)
    I.gates.length (tE b B C (Layout.mk I.gates.length b L).size + 3) hGw (by decide)
    (by
      rintro g s' hg ⟨hcs', hfr', hout', hinv', hBase'⟩ hig hng
      have hgle := addr_g_le (G := I.gates.length) (b := b) (L := L) (sl := sl) (j := j)
        (show g + 1 ≤ I.gates.length from hg)
      obtain ⟨s1, he1, hv1, hF1⟩ := st_mov (x := pre ++ I.encode) (w := w) rAE rBase s'
      obtain ⟨s2, he2, hv2, hF2⟩ := st_clr (x := pre ++ I.encode) (w := w) (rg 65) s1
      have hF12 : FrA (fun q => q = rAE ∨ q = rg 65) s' s2 :=
        (hF1.mono (fun q h => Or.inl h)).trans (hF2.mono (fun q h => Or.inr h))
      have hfr12 : FrV Se s' s2 := hF12.toV (by rintro q (rfl | rfl) <;> decide)
      have hcs2 : CoreState pre I b L w c s2 := cs_frA hcs' hF12 (by
        rintro q (rfl | rfl) <;> decide) (he2.regOK (he1.regOK hcs'.1))
      have r2 : ∀ q : Reg, q.val < 96 → ¬ Sg q.val → s2.reg q = s.reg q := fun q h1 h2 => by
        rw [hfr12 q h1 (fun e => h2 (Se_Sg _ e)), hfr' q h1 h2]
      obtain ⟨s3, t3, he3, ⟨hcs3, hfr3, hout3, hinv3⟩, ht3⟩ :=
        eLoop_spec hL hC hV hb hcL hcC post hsl hslL hj hjb c0 hg s2 hcs2
          ((r2 _ (by decide) (by decide)).trans h4) ((r2 _ (by decide) (by decide)).trans h5)
          ((r2 _ (by decide) (by decide)).trans h6)
          (by rw [hF12.1 _ (by decide), hig])
          ((r2 _ (by decide) (by decide)).trans hE) ((r2 _ (by decide) (by decide)).trans hWp)
          hv2 (by rw [hF2.1 _ (by decide), hv1, hBase'])
          (by rw [hF12.2.1]; exact hinv') hszw hw2 hw128
      rw [hB, hCb] at ht3
      have hBase3 : s3.reg rBase = addr I.gates.length b L sl j g 0 0 := by
        rw [hfr3 _ (by decide) (by decide), hF12.1 _ (by decide), hBase']
      have hBlk3 : s3.reg rBlk = EE b * WW b := by
        rw [hfr3 _ (by decide) (by decide)]; exact (r2 _ (by decide) (by decide)).trans hBlk
      obtain ⟨s4, he4, hv4, hF4⟩ := st_add (x := pre ++ I.encode) (w := w) rBase rBlk s3 (by
        rw [hBase3, hBlk3, ← addr_g]; omega)
      have hcs4 : CoreState pre I b L w c s4 :=
        cs_frA hcs3 hF4 (by rintro q rfl; decide) (he4.regOK hcs3.1)
      have hfr4 : FrV Sg s s4 :=
        (hfr'.trans ((hfr12.mono Se_Sg).trans (hfr3.mono Se_Sg))).trans
          (hF4.toV (by rintro q rfl; decide))
      refine ⟨s4, 1 + (1 + (t3 + 1)), .seq he1 (.seq he2 (.seq he3 he4)),
        ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by omega⟩
      · exact cs_frA hcs4 ((FrA.refl (fun q => q = rg 64) s4).set rfl _)
          (by rintro q rfl; decide) (hcs4.1.setReg (by omega))
      · exact hfr4.set (by decide) _
      · show s4.out = s.out
        rw [hF4.2.2.1, hout3, hF12.2.2.1, hout']
      · show Inv c0 s4.cat _ _
        rw [hF4.2.1]; exact hinv3
      · rw [setReg_reg_ne _ _ (by decide), hv4, hBase3, hBlk3, ← addr_g]
      · rw [hF4.1 _ (by decide), hfr3 _ (by decide) (by decide), hF12.1 _ (by decide), hig]
      · rw [hF4.1 _ (by decide), hfr3 _ (by decide) (by decide), hF12.1 _ (by decide), hng])
    s ⟨hcs, FrV.refl _ _, rfl, hinv, hBase⟩ h64 hG
  obtain ⟨s', t, he, ⟨⟨h1, h2, h3, h4', -⟩, -, -⟩, ht⟩ := hloop
  refine ⟨s', t, he, ⟨h1, h2, h3, h4'⟩, le_trans ht ?_⟩
  unfold tG
  exact Nat.mul_le_mul le_rfl (by omega)

/-! ### The loop over gates (top level) -/

abbrev Stop (v : ℕ) : Prop := v = 64 ∨ v = 67 ∨ v = 68 ∨ 86 ≤ v

theorem Scell_Stop : ∀ v, Scell v → Stop v := fun v h => by
  unfold Scell at h; unfold Stop; omega

def topBody (PL : Prog NR) : Prog NR :=
  .seq (.op (.mov rAddr rBase)) (.seq (.op (.add rAddr (rg 64))) (cellStep PL))

theorem topLoop_spec {PL : Prog NR} {cL kL : ℕ} (hL : LBOK PL cL kL) {pre : List Bool}
    {I : Instance} (hV : I.Valid) {b L c : ℕ} (hb : 1 ≤ b) (hcL : cL ≤ c) {sl : ℕ}
    (post : Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L)
    (c0 : List Bool) (s : St NR) (hcs : CoreState pre I b L w c s)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = b + 1)
    (h6 : s.reg (rg 6) = if post then 1 else 0)
    (hG : s.reg rG = I.gates.length) (hBase : s.reg rBase = sl * I.gates.length)
    (h65 : s.reg (rg 65) = code b Finset.univ)
    (h66 : s.reg (rg 66) = stc b Finset.univ (readoutStates b)) (h64 : s.reg (rg 64) = 0)
    (hinv : Inv c0 s.cat (TTop I b L c0 sl post) (sl * I.gates.length))
    (hszw : (Layout.mk I.gates.length b L).size < 2 ^ w) (hw2 : 2 < 2 ^ w)
    (hGw : I.gates.length < 2 ^ w) :
    Terminates (pre ++ I.encode) w (forUp (rg 64) rG (topBody PL)) s
      (fun s' => CoreState pre I b L w c s' ∧ FrV Stop s s' ∧ s'.out = s.out ∧
        Inv c0 s'.cat (TTop I b L c0 sl post) (sl * I.gates.length + I.gates.length))
      ((I.gates.length + 1) * (tCell (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL)
        (Layout.mk I.gates.length b L).size + 4)) := by
  have hGL : sl * I.gates.length + I.gates.length ≤ (L + 1) * I.gates.length := by
    have h1 : (sl + 1) * I.gates.length ≤ (L + 1) * I.gates.length :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (sl + 1) * I.gates.length = sl * I.gates.length + I.gates.length := by ring
    omega
  have hsz : (L + 1) * I.gates.length ≤ (Layout.mk I.gates.length b L).size :=
    Nat.le_add_right _ _
  generalize hB : ((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ kL = B at *
  have hloop := forUp' (x := pre ++ I.encode) (w := w) (i := rg 64) (n := rG)
    (body := topBody PL)
    (fun g s' => CoreState pre I b L w c s' ∧ FrV Stop s s' ∧ s'.out = s.out ∧
      Inv c0 s'.cat (TTop I b L c0 sl post) (sl * I.gates.length + g))
    I.gates.length (tCell B (Layout.mk I.gates.length b L).size + 2) hGw (by decide)
    (by
      rintro g s' hg ⟨hcs', hfr', hout', hinv'⟩ hig hng
      have hBase' : s'.reg rBase = sl * I.gates.length :=
        (hfr' _ (by decide) (by decide)).trans hBase
      obtain ⟨s1, he1, hv1, hF1⟩ := st_mov (x := pre ++ I.encode) (w := w) rAddr rBase s'
      obtain ⟨s2, he2, hv2, hF2⟩ := st_add (x := pre ++ I.encode) (w := w) rAddr (rg 64) s1 (by
        rw [hv1, hBase', hF1.1 _ (by decide), hig]; omega)
      have hF12 := hF1.trans hF2
      have ha2 : s2.reg rAddr = sl * I.gates.length + g := by
        rw [hv2, hv1, hBase', hF1.1 _ (by decide), hig]
      have hcs2 : CoreState pre I b L w c s2 :=
        cs_frA hcs' hF12 (by rintro q rfl; decide) (he2.regOK (he1.regOK hcs'.1))
      have r2 : ∀ q : Reg, q.val < 96 → ¬ Stop q.val → s2.reg q = s.reg q := fun q h1 h2 => by
        rw [hF12.1 q (fun e => h2 (by rw [e]; decide)), hfr' q h1 h2]
      obtain ⟨s3, t3, he3, ⟨⟨βc, hβ, hcat3⟩, hfr3, hout3, hcs3⟩, ht3⟩ :=
        cellStep_spec hL hV hb hcL post hsl hslL (by omega : 1 ≤ b + 1) le_rfl hg Finset.univ
          (readoutStates b) (inLevel_univ b) s2 hcs2
          ((r2 _ (by decide) (by decide)).trans h4) ((r2 _ (by decide) (by decide)).trans h5)
          ((r2 _ (by decide) (by decide)).trans h6)
          (by rw [hF12.1 _ (by decide), hig])
          ((r2 _ (by decide) (by decide)).trans h65) ((r2 _ (by decide) (by decide)).trans h66)
          _ ha2 (by omega) hw2
      rw [hB] at ht3
      have hcat2 : s2.cat = s'.cat := hF12.2.1
      have hst := stable_top (post := post) hsl hslL (inv_same hinv')
      have hinv3 : Inv c0 s3.cat (TTop I b L c0 sl post) (sl * I.gates.length + (g + 1)) := by
        rw [hcat3, hcat2, ← Nat.add_assoc]
        refine inv_step βc hinv' (lt_of_lt_of_le (by omega) hcs'.2.2.2.2.2.2.2.1)
          (fun β hT => ?_) ⟨_, g, hg, rfl, rfl⟩
        obtain ⟨g', hg', he, rfl⟩ := hT
        have hgg : g' = g := by omega
        subst hgg
        rw [← hβ Finset.univ (readoutStates b) (inLevel_univ b) rfl rfl, hcat2]
        exact (betaBit_congr I b L s'.cat c0 sl (b + 1) post g' Finset.univ (readoutStates b)
          hst.1 hst.2).symm
      refine ⟨s3, 1 + (1 + t3), .seq he1 (.seq he2 he3), ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by
        unfold tCell at *; omega⟩
      · exact cs_frA hcs3 ((FrA.refl (fun q => q = rg 64) s3).set rfl _)
          (by rintro q rfl; decide) (hcs3.1.setReg (by omega))
      · exact ((hfr'.trans ((hF12.toV (by rintro q rfl; decide)).trans
          (hfr3.mono Scell_Stop))).set (by decide) _)
      · show s3.out = s.out
        rw [hout3, hF12.2.2.1, hout']
      · exact hinv3
      · rw [hfr3 _ (by decide) (by decide), hF12.1 _ (by decide), hig]
      · rw [hfr3 _ (by decide) (by decide), hF12.1 _ (by decide), hng])
    s ⟨hcs, FrV.refl _ _, rfl, hinv⟩ h64 hG
  obtain ⟨s', t, he, ⟨⟨h1, h2, h3, h4'⟩, -, -⟩, ht⟩ := hloop
  exact ⟨s', t, he, ⟨h1, h2, h3, h4'⟩, le_trans ht (Nat.mul_le_mul le_rfl (by omega))⟩


/-! ### Widths -/

theorem EE_eq (b : ℕ) : EE b = 2 ^ (128 * b + 128) := by
  unfold EE; rw [← pow_mul]; congr 1; ring

theorem WW_eq (b : ℕ) : WW b = 2 ^ (128 * b) := by
  unfold WW; rw [← pow_mul]; congr 1; ring

theorem width_facts (n b L w G : ℕ) (hb : 1 ≤ b) (hG : G ≤ n)
    (hw : 400 * (logBudget n + b + L * Nat.log 2 (b + 2)) ≤ w) :
    (Layout.mk G b L).size + 2 ^ (256 * b + 130) + n + 2 < 2 ^ w := by
  have hlb : n + 2 < 2 ^ logBudget n := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlg : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
  generalize logBudget n = lb at *
  generalize Nat.log 2 (b + 2) = lg at *
  have hLlg : L ≤ L * lg := Nat.le_mul_of_pos_right _ hlg
  have hL1 : L + 1 ≤ 2 ^ (L * lg) :=
    le_trans (Nat.lt_two_pow_self (n := L)) (Nat.pow_le_pow_right (by norm_num) hLlg)
  have hlb1 : 1 ≤ lb := by
    rcases Nat.eq_zero_or_pos lb with h | h
    · rw [h] at hlb; simp at hlb
    · exact h
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
  have hexp1 : L * lg + lb + (257 * b + 129) ≤ w' := by omega
  have hexp2 : 256 * b + 130 ≤ w' := by omega
  have hexp3 : lb ≤ w' := by omega
  have hP : (2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128 = 2 ^ (256 * b + 128) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hbb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have hs1 : (Layout.mk G b L).size ≤ 2 ^ (L * lg) * 2 ^ lb * 2 ^ (257 * b + 129) := by
    show (L + 1) * G + L * b * G * ((2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128) ≤ _
    rw [hP]
    have e257 : 2 ^ (257 * b + 129) = 2 * (2 ^ b * 2 ^ (256 * b + 128)) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    have hQ : 1 ≤ 2 ^ b * 2 ^ (256 * b + 128) := Nat.mul_pos (by positivity) (by positivity)
    calc (L + 1) * G + L * b * G * 2 ^ (256 * b + 128)
        ≤ (L + 1) * n + (L + 1) * 2 ^ b * n * 2 ^ (256 * b + 128) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hG)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ L) hbb) hG) le_rfl)
      _ = (L + 1) * n * (1 + 2 ^ b * 2 ^ (256 * b + 128)) := by ring
      _ ≤ (L + 1) * n * (2 * (2 ^ b * 2 ^ (256 * b + 128))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (L + 1) * n * 2 ^ (257 * b + 129) := by rw [e257]
      _ ≤ 2 ^ (L * lg) * 2 ^ lb * 2 ^ (257 * b + 129) :=
          Nat.mul_le_mul (Nat.mul_le_mul hL1 (by omega)) le_rfl
  have hs2 : 2 ^ (L * lg) * 2 ^ lb * 2 ^ (257 * b + 129) ≤ 2 ^ w' := by
    rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hexp1
  have h2 : 2 ^ (256 * b + 130) ≤ 2 ^ w' := Nat.pow_le_pow_right (by norm_num) hexp2
  have h3 : 2 ^ lb ≤ 2 ^ w' := Nat.pow_le_pow_right (by norm_num) hexp3
  have h4 : 2 ^ (w' + 2) = 4 * 2 ^ w' := by rw [pow_add]; ring
  have hpos : 0 < 2 ^ w' := by positivity
  omega

/-! ### Time arithmetic -/

theorem time_int (M B C S W1 E1 G1 mk su rd t1 t2 t3 : ℕ) (hM : 100 ≤ M) (hB : B ≤ M)
    (hC : C ≤ M) (hS : S ≤ M) (hW : W1 ≤ M) (hE : E1 ≤ M) (hG : G1 ≤ M) (hmk : mk ≤ M)
    (hsu : su ≤ M) (hrd : rd ≤ M) (h1 : t1 ≤ rd) (h2 : t2 ≤ su)
    (h3 : t3 ≤ G1 * (E1 * (C + (mk + W1 * (2 * B + 5 * S + 20 + 4) + 3) + 2) + 5)) :
    t1 + ((t2 + t3) + 1) ≤ M ^ 5 := by
  have a1 : 2 * B + 5 * S + 20 + 4 ≤ 8 * M := by omega
  have a2 : W1 * (2 * B + 5 * S + 20 + 4) ≤ M * (8 * M) := Nat.mul_le_mul hW a1
  generalize W1 * (2 * B + 5 * S + 20 + 4) = X2 at *
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have e2 : M * (8 * M) = 8 * (M * M) := by ring
  generalize hM2 : M * M = M2 at *
  have a3 : C + (mk + X2 + 3) + 2 ≤ 11 * M2 := by omega
  have a4 : E1 * (C + (mk + X2 + 3) + 2) ≤ M * (11 * M2) := Nat.mul_le_mul hE a3
  generalize E1 * (C + (mk + X2 + 3) + 2) = X3 at *
  have hM3 : M2 ≤ M * M2 := Nat.le_mul_of_pos_left _ (by omega)
  have e3 : M * (11 * M2) = 11 * (M * M2) := by ring
  generalize hM3' : M * M2 = M3 at *
  have a5 : X3 + 5 ≤ 12 * M3 := by omega
  have a6 : G1 * (X3 + 5) ≤ M * (12 * M3) := Nat.mul_le_mul hG a5
  generalize G1 * (X3 + 5) = X4 at *
  have hM4 : M3 ≤ M * M3 := Nat.le_mul_of_pos_left _ (by omega)
  have e4 : M * (12 * M3) = 12 * (M * M3) := by ring
  generalize hM4' : M * M3 = M4 at *
  have a7 : t1 + ((t2 + t3) + 1) ≤ 15 * M4 := by omega
  calc t1 + ((t2 + t3) + 1) ≤ 15 * M4 := a7
    _ ≤ M * M4 := Nat.mul_le_mul_right _ (by omega)
    _ = M ^ 5 := by rw [← hM4', ← hM3', ← hM2]; ring

theorem time_top (M B S G1 su rd t1 t2 t3 : ℕ) (hM : 100 ≤ M) (hB : B ≤ M)
    (hS : S ≤ M) (hG : G1 ≤ M) (hsu : su ≤ M) (hrd : rd ≤ M) (h1 : t1 ≤ rd) (h2 : t2 ≤ su)
    (h3 : t3 ≤ G1 * (2 * B + 5 * S + 20 + 4)) :
    t1 + ((t2 + t3) + 1) ≤ M ^ 5 := by
  have a1 : 2 * B + 5 * S + 20 + 4 ≤ 8 * M := by omega
  have a2 : G1 * (2 * B + 5 * S + 20 + 4) ≤ M * (8 * M) := Nat.mul_le_mul hG a1
  generalize G1 * (2 * B + 5 * S + 20 + 4) = X2 at *
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have e2 : M * (8 * M) = 8 * (M * M) := by ring
  generalize hM2 : M * M = M2 at *
  have a7 : t1 + ((t2 + t3) + 1) ≤ 11 * M2 := by omega
  have hM3 : M2 ≤ M * M2 := Nat.le_mul_of_pos_left _ (by omega)
  have hM4 : M * M2 ≤ M * (M * M2) := Nat.mul_le_mul_left _ hM3
  have hM5 : M * (M * M2) ≤ M * (M * (M * M2)) := Nat.mul_le_mul_left _ hM4
  calc t1 + ((t2 + t3) + 1) ≤ 11 * M2 := a7
    _ ≤ M * M2 := Nat.mul_le_mul_right _ (by omega)
    _ ≤ M * (M * (M * M2)) := le_trans hM4 hM5
    _ = M ^ 5 := by rw [← hM2]; ring

theorem su_bound (b L sl j : ℕ) (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j) (hjb : j ≤ b) :
    520 + (1152 * b + 410) +
        (3 * ((sl - 1) + ((sl - 1) * b + (j - 1)) + (L + 1)) + 768 * b + 420) + 1 ≤
      1920 * b + 3 * (L * b) + 6 * L + 1400 := by
  have q1 : (sl - 1) * b + b = (sl - 1 + 1) * b := by ring
  have q2 : (sl - 1 + 1) * b ≤ L * b := Nat.mul_le_mul_right _ (by omega)
  omega

theorem basics (n b L G kL kC : ℕ) (hn : G + 2 ≤ n) (hb : 1 ≤ b) :
    100 ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    ((L + 1) * n * 2 ^ b) ^ kL ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    ((L + 1) * n * 2 ^ b) ^ kC ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    (Layout.mk G b L).size ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    WW b + 1 ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    EE b + 1 ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    G + 1 ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    tMk b ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    1920 * b + 3 * (L * b) + 6 * L + 1400 ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) ∧
    2 * cU (n + 2) + 4 ≤ ((L + 1) * n * 2 ^ b) ^ (kL + kC + 300) := by
  have hsz := size_le G b L n (by omega) (by omega)
  have h2b : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hbb : b < 2 ^ b := Nat.lt_two_pow_self
  have hnA : n * 2 ^ b ≤ (L + 1) * n * 2 ^ b := by
    calc n * 2 ^ b = 1 * n * 2 ^ b := by ring
      _ ≤ (L + 1) * n * 2 ^ b :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos L) le_rfl) le_rfl
  have hLA : (L + 1) * 2 ^ b ≤ (L + 1) * n * 2 ^ b := by
    calc (L + 1) * 2 ^ b = (L + 1) * 1 * 2 ^ b := by ring
      _ ≤ (L + 1) * n * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl
  have hL300 : ∀ k, k ≠ 0 → L + 1 ≤ (L + 1) ^ k := fun k hk => Nat.le_self_pow hk _
  have h1 : (L + 1) * n ^ 300 * 2 ^ (300 * b) ≤ ((L + 1) * n * 2 ^ b) ^ 300 := by
    rw [mul_pow, mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hL300 300 (by omega)) le_rfl)
      (le_of_eq (by rw [Nat.mul_comm]))
  generalize hA : (L + 1) * n * 2 ^ b = A at *
  have hn2 : 2 * 2 ≤ n * 2 ^ b := Nat.mul_le_mul (by omega) h2b
  have hA4 : 4 ≤ A := by omega
  have hnn : n * 2 ≤ n * 2 ^ b := Nat.mul_le_mul_left _ h2b
  have hnA' : n + 2 ≤ A := by omega
  have h2A' : 1 * 2 ^ b ≤ (L + 1) * 2 ^ b := Nat.mul_le_mul_right _ (Nat.succ_pos L)
  have h2A : 2 ^ b ≤ A := by omega
  have hbA : b ≤ A := by omega
  have hLb : L * b ≤ (L + 1) * 2 ^ b := Nat.mul_le_mul (Nat.le_succ L) hbb.le
  have hLbA : L * b ≤ A := by omega
  have hL1 : (L + 1) * 1 ≤ (L + 1) * 2 ^ b := Nat.mul_le_mul_left _ (by omega)
  have hLA' : L ≤ A := by omega
  have hpow : ∀ k, k ≤ kL + kC + 300 → A ^ k ≤ A ^ (kL + kC + 300) :=
    fun k hk => Nat.pow_le_pow_right (by omega) hk
  have h4k : ∀ k, 4 ^ k ≤ A ^ k := fun k => Nat.pow_le_pow_left hA4 k
  refine ⟨?_, hpow _ (by omega), hpow _ (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 100 ≤ 4 ^ 4 := by norm_num
      _ ≤ A ^ 4 := h4k 4
      _ ≤ _ := hpow 4 (by omega)
  · exact le_trans hsz (le_trans h1 (hpow 300 (by omega)))
  · have hW : WW b ≤ A ^ 128 := Nat.pow_le_pow_left h2A 128
    have h129 : A ^ 129 = A * A ^ 128 := by ring
    have h2 : 2 * A ^ 128 ≤ A * A ^ 128 := Nat.mul_le_mul_right _ (by omega)
    have hp : 1 ≤ A ^ 128 := Nat.one_le_pow _ _ (by omega)
    exact le_trans (by omega) (hpow 129 (by omega))
  · have e464 : (4 : ℕ) ^ 64 = 2 ^ 128 := by norm_num
    have e2b : (2 : ℕ) ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
    have e : EE b = 4 ^ 64 * (2 ^ b) ^ 128 := by
      unfold EE; rw [e2b, mul_pow, e464]; ring
    have hE : EE b ≤ A ^ 64 * A ^ 128 := by
      rw [e]; exact Nat.mul_le_mul (h4k 64) (Nat.pow_le_pow_left h2A 128)
    have h193 : A ^ 193 = A * (A ^ 64 * A ^ 128) := by ring
    have h2 : 2 * (A ^ 64 * A ^ 128) ≤ A * (A ^ 64 * A ^ 128) :=
      Nat.mul_le_mul_right _ (by omega)
    have hp : 1 ≤ A ^ 64 * A ^ 128 :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    exact le_trans (by omega) (hpow 193 (by omega))
  · have h11 : A ^ 1 = A := pow_one A
    exact le_trans (by omega) (hpow 1 (by omega))
  · unfold tMk
    have h5 : 4 ^ 5 ≤ A ^ 5 := h4k 5
    have h45 : (4 : ℕ) ^ 5 = 1024 := by norm_num
    have hb5 : 384 * b ≤ A ^ 5 * A :=
      le_trans (Nat.mul_le_mul (by omega : 384 ≤ A ^ 5) hbA) le_rfl
    have h7 : A ^ 7 = A * (A ^ 5 * A) := by ring
    have h2 : 2 * (A ^ 5 * A) ≤ A * (A ^ 5 * A) := Nat.mul_le_mul_right _ (by omega)
    have h55 : A ^ 5 ≤ A ^ 5 * A := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (by omega) (hpow 7 (by omega))
  · have h6 : 4 ^ 6 ≤ A ^ 6 := h4k 6
    have h46 : (4 : ℕ) ^ 6 = 4096 := by norm_num
    have hlin : 1920 * b + 3 * (L * b) + 6 * L ≤ 1929 * A := by omega
    have hb6 : 1929 * A ≤ A ^ 6 * A := Nat.mul_le_mul (by omega) le_rfl
    have h8 : A ^ 8 = A * (A ^ 6 * A) := by ring
    have h2 : 2 * (A ^ 6 * A) ≤ A * (A ^ 6 * A) := Nat.mul_le_mul_right _ (by omega)
    have h66 : A ^ 6 ≤ A ^ 6 * A := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (by omega) (hpow 8 (by omega))
  · unfold cU
    have hc1 : (n + 2) * (6 * (n + 2) + 3) ≤ A * (6 * A + 3) :=
      Nat.mul_le_mul hnA' (by omega)
    have hc2 : A * (6 * A + 3) = 6 * (A * A) + 3 * A := by ring
    have hc3 : 4 * A ≤ A * A := Nat.mul_le_mul_right _ hA4
    have hc4 : 4 * (A * A) ≤ A * (A * A) := Nat.mul_le_mul_right _ hA4
    have hc5 : 4 * (A * (A * A)) ≤ A * (A * (A * A)) := Nat.mul_le_mul_right _ hA4
    have h44 : A ^ 4 = A * (A * (A * A)) := by ring
    exact le_trans (by omega) (hpow 4 (by omega))

/-! ### Setup fragments -/

def expo : Prog NR :=
  .seq (.op (.clr rX)) (.seq (incK 128 rX) (.seq (.op (.clr rX2))
    (.seq (addTimes rX2 rT (rg 1) rX) (.seq (.op (.mov rX3 rX2)) (.op (.add rX3 rX))))))

abbrev SX (q : Reg) : Prop := q = rX ∨ q = rX2 ∨ q = rX3 ∨ q = rT

theorem expo_spec (s : St NR) (b : ℕ) (h1 : s.reg (rg 1) = b) (hw : 128 * b + 128 < 2 ^ w) :
    Terminates x w expo s
      (fun s' => s'.reg rX2 = 128 * b ∧ s'.reg rX3 = 128 * b + 128 ∧ FrA SX s s') 520 := by
  obtain ⟨s1, he1, hv1, hF1⟩ := st_clr (x := x) (w := w) rX s
  obtain ⟨s2, t2, he2, ⟨hv2, hF2⟩, ht2⟩ := incK_spec (x := x) (w := w) rX 128 s1 0 hv1 (by omega)
  obtain ⟨s3, he3, hv3, hF3⟩ := st_clr (x := x) (w := w) rX2 s2
  have hX3 : s3.reg rX = 128 := by rw [hF3.1 _ (by decide), hv2]
  have h13 : s3.reg (rg 1) = b := by
    rw [hF3.1 _ (by decide), hF2.1 _ (by decide), hF1.1 _ (by decide), h1]
  obtain ⟨s4, t4, he4, ⟨hv4, hF4⟩, ht4⟩ := addTimes_spec (x := x) (w := w) rX2 rT (rg 1) rX
    (by decide) (by decide) (by decide) s3 0 b 128 hv3 h13 hX3 (by omega)
  obtain ⟨s5, he5, hv5, hF5⟩ := st_mov (x := x) (w := w) rX3 rX2 s4
  have hX5 : s5.reg rX = 128 := by rw [hF5.1 _ (by decide), hF4.1 _ (by decide), hX3]
  obtain ⟨s6, he6, hv6, hF6⟩ := st_add (x := x) (w := w) rX3 rX s5 (by
    rw [hv5, hv4, hX5]; omega)
  refine ⟨s6, 1 + (t2 + (1 + (t4 + (1 + 1)))),
    .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5 he6)))), ⟨?_, ?_, ?_⟩, by omega⟩
  · rw [hF6.1 _ (by decide), hF5.1 _ (by decide), hv4]; omega
  · rw [hv6, hv5, hv4, hX5]; omega
  · exact ((((hF1.mono (by rintro q rfl; decide)).trans
      (hF2.mono (by rintro q rfl; decide))).trans
      (hF3.mono (by rintro q rfl; decide))).trans
      (hF4.mono (by rintro q (rfl | rfl) <;> decide))).trans
      ((hF5.mono (by rintro q rfl; decide)).trans (hF6.mono (by rintro q rfl; decide)))

def pows : Prog NR :=
  .seq (pow2 rE rX3) (.seq (pow2 rWp rX2) (.seq (.op (.mov rBlk rE)) (shlBy rBlk rT rX2)))

abbrev SP (q : Reg) : Prop := q = rE ∨ q = rWp ∨ q = rBlk ∨ q = rT

theorem pows_spec (s : St NR) (b : ℕ) (h2 : s.reg rX2 = 128 * b)
    (h3 : s.reg rX3 = 128 * b + 128) (hw : 2 ^ (256 * b + 128) < 2 ^ w) :
    Terminates x w pows s
      (fun s' => s'.reg rE = EE b ∧ s'.reg rWp = WW b ∧ s'.reg rBlk = EE b * WW b ∧
        FrA SP s s') (1152 * b + 410) := by
  have hw1 : 2 ^ (128 * b + 128) < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hw
  have hw2 : 2 ^ (128 * b) < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hw
  have hprod : 2 ^ (128 * b + 128) * 2 ^ (128 * b) = 2 ^ (256 * b + 128) := by
    rw [← pow_add]; congr 1; ring
  obtain ⟨s1, t1, he1, ⟨hv1, hF1⟩, ht1⟩ := pow2_spec (x := x) (w := w) rE rX3 (by decide)
    (by decide) s (128 * b + 128) h3 hw1
  obtain ⟨s2, t2, he2, ⟨hv2, hF2⟩, ht2⟩ := pow2_spec (x := x) (w := w) rWp rX2 (by decide)
    (by decide) s1 (128 * b) (by rw [hF1.1 _ (by decide), h2]) hw2
  obtain ⟨s3, he3, hv3, hF3⟩ := st_mov (x := x) (w := w) rBlk rE s2
  have hE2 : s2.reg rE = 2 ^ (128 * b + 128) := by rw [hF2.1 _ (by decide), hv1]
  obtain ⟨s4, t4, he4, ⟨hv4, hF4⟩, ht4⟩ := shlBy_spec (x := x) (w := w) rBlk rT rX2 (by decide)
    s3 (2 ^ (128 * b + 128)) (128 * b) (by rw [hv3, hE2])
    (by rw [hF3.1 _ (by decide), hF2.1 _ (by decide), hF1.1 _ (by decide), h2])
    (by rw [hprod]; exact hw)
  refine ⟨s4, t1 + (t2 + (1 + t4)), .seq he1 (.seq he2 (.seq he3 he4)), ⟨?_, ?_, ?_, ?_⟩,
    by omega⟩
  · rw [hF4.1 _ (by decide), hF3.1 _ (by decide), hE2, EE_eq]
  · rw [hF4.1 _ (by decide), hF3.1 _ (by decide), hv2, WW_eq]
  · rw [hv4, EE_eq, WW_eq]
  · exact (((hF1.mono (by rintro q (rfl | rfl) <;> decide)).trans
      (hF2.mono (by rintro q (rfl | rfl) <;> decide))).trans
      (hF3.mono (by rintro q rfl; decide))).trans
      (hF4.mono (by rintro q (rfl | rfl) <;> decide))

def base : Prog NR :=
  .seq (.op (.clr rAE)) (.seq (.op (.mov rT2 (rg 4))) (.seq (.op (.dec rT2))
  (.seq (addTimes rAE rT (rg 1) rT2) (.seq (.op (.mov rT2 (rg 5))) (.seq (.op (.dec rT2))
  (.seq (.op (.add rAE rT2)) (.seq (.op (.clr rBase)) (.seq (addTimes rBase rT rG rAE)
  (.seq (shlBy rBase rT rX2) (.seq (shlBy rBase rT rX3) (.seq (.op (.mov rT2 (rg 2)))
  (.seq (.op (.inc rT2)) (addTimes rBase rT rG rT2)))))))))))))

abbrev SB (q : Reg) : Prop := q = rAE ∨ q = rT2 ∨ q = rBase ∨ q = rT

theorem base_spec (s : St NR) (G b L sl j : ℕ) (h1 : s.reg (rg 1) = b)
    (h2 : s.reg (rg 2) = L) (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (hG : s.reg rG = G) (hX2 : s.reg rX2 = 128 * b) (hX3 : s.reg rX3 = 128 * b + 128)
    (hG1 : 1 ≤ G) (hlo : lo G b L sl j < 2 ^ w) (hLw : L + 1 < 2 ^ w) :
    Terminates x w base s (fun s' => s'.reg rBase = lo G b L sl j ∧ FrA SB s s')
      (3 * ((sl - 1) + ((sl - 1) * b + (j - 1)) + (L + 1)) + 768 * b + 420) := by
  have e_lo : lo G b L sl j =
      ((sl - 1) * b + (j - 1)) * G * 2 ^ (128 * b) * 2 ^ (128 * b + 128) + (L + 1) * G := by
    unfold lo; rw [EE_eq, WW_eq]; ring
  have hP1 : 0 < 2 ^ (128 * b) := by positivity
  have hP2 : 0 < 2 ^ (128 * b + 128) := by positivity
  generalize hblk : (sl - 1) * b + (j - 1) = blk at *
  have q1 : blk ≤ blk * G := Nat.le_mul_of_pos_right _ hG1
  have q2 : blk * G ≤ blk * G * 2 ^ (128 * b) := Nat.le_mul_of_pos_right _ hP1
  have q3 : blk * G * 2 ^ (128 * b) ≤ blk * G * 2 ^ (128 * b) * 2 ^ (128 * b + 128) :=
    Nat.le_mul_of_pos_right _ hP2
  obtain ⟨s1, he1, hv1, hF1⟩ := st_clr (x := x) (w := w) rAE s
  have F1 : FrA SB s s1 := hF1.mono (by rintro q rfl; decide)
  obtain ⟨s2, he2, hv2, hF2⟩ := st_mov (x := x) (w := w) rT2 (rg 4) s1
  have F2 : FrA SB s s2 := F1.trans (hF2.mono (by rintro q rfl; decide))
  obtain ⟨s3, he3, hv3, hF3⟩ := st_dec (x := x) (w := w) rT2 s2
  have F3 : FrA SB s s3 := F2.trans (hF3.mono (by rintro q rfl; decide))
  have hT3 : s3.reg rT2 = sl - 1 := by rw [hv3, hv2, F1.1 _ (by decide), h4]
  have hA3 : s3.reg rAE = 0 := by rw [hF3.1 _ (by decide), hF2.1 _ (by decide), hv1]
  obtain ⟨s4, t4, he4, ⟨hv4, hF4⟩, ht4⟩ := addTimes_spec (x := x) (w := w) rAE rT (rg 1) rT2
    (by decide) (by decide) (by decide) s3 0 b (sl - 1) hA3 ((F3.1 _ (by decide)).trans h1) hT3
    (by omega)
  have F4 : FrA SB s s4 := F3.trans (hF4.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s5, he5, hv5, hF5⟩ := st_mov (x := x) (w := w) rT2 (rg 5) s4
  have F5 : FrA SB s s5 := F4.trans (hF5.mono (by rintro q rfl; decide))
  obtain ⟨s6, he6, hv6, hF6⟩ := st_dec (x := x) (w := w) rT2 s5
  have F6 : FrA SB s s6 := F5.trans (hF6.mono (by rintro q rfl; decide))
  have hT6 : s6.reg rT2 = j - 1 := by rw [hv6, hv5, F4.1 _ (by decide), h5]
  have hA6 : s6.reg rAE = 0 + (sl - 1) * b := by
    rw [hF6.1 _ (by decide), hF5.1 _ (by decide), hv4]
  obtain ⟨s7, he7, hv7, hF7⟩ := st_add (x := x) (w := w) rAE rT2 s6 (by
    rw [hA6, hT6]; omega)
  have F7 : FrA SB s s7 := F6.trans (hF7.mono (by rintro q rfl; decide))
  have hA7 : s7.reg rAE = blk := by rw [hv7, hA6, hT6]; omega
  obtain ⟨s8, he8, hv8, hF8⟩ := st_clr (x := x) (w := w) rBase s7
  have F8 : FrA SB s s8 := F7.trans (hF8.mono (by rintro q rfl; decide))
  obtain ⟨s9, t9, he9, ⟨hv9, hF9⟩, ht9⟩ := addTimes_spec (x := x) (w := w) rBase rT rG rAE
    (by decide) (by decide) (by decide) s8 0 G blk hv8 ((F8.1 _ (by decide)).trans hG)
    (by rw [hF8.1 _ (by decide), hA7]) (by omega)
  have F9 : FrA SB s s9 := F8.trans (hF9.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s10, t10, he10, ⟨hv10, hF10⟩, ht10⟩ := shlBy_spec (x := x) (w := w) rBase rT rX2
    (by decide) s9 (0 + blk * G) (128 * b) hv9 ((F9.1 _ (by decide)).trans hX2)
    (by rw [Nat.zero_add]; omega)
  have F10 : FrA SB s s10 := F9.trans (hF10.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s11, t11, he11, ⟨hv11, hF11⟩, ht11⟩ := shlBy_spec (x := x) (w := w) rBase rT rX3
    (by decide) s10 ((0 + blk * G) * 2 ^ (128 * b)) (128 * b + 128) hv10
    ((F10.1 _ (by decide)).trans hX3) (by rw [Nat.zero_add]; omega)
  have F11 : FrA SB s s11 := F10.trans (hF11.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s12, he12, hv12, hF12⟩ := st_mov (x := x) (w := w) rT2 (rg 2) s11
  have F12 : FrA SB s s12 := F11.trans (hF12.mono (by rintro q rfl; decide))
  obtain ⟨s13, he13, hv13, hF13⟩ := st_inc (x := x) (w := w) rT2 s12 (by
    rw [hv12, F11.1 _ (by decide), h2]; exact hLw)
  have F13 : FrA SB s s13 := F12.trans (hF13.mono (by rintro q rfl; decide))
  have hT13 : s13.reg rT2 = L + 1 := by rw [hv13, hv12, F11.1 _ (by decide), h2]
  have hB13 : s13.reg rBase = (0 + blk * G) * 2 ^ (128 * b) * 2 ^ (128 * b + 128) := by
    rw [hF13.1 _ (by decide), hF12.1 _ (by decide), hv11]
  obtain ⟨s14, t14, he14, ⟨hv14, hF14⟩, ht14⟩ := addTimes_spec (x := x) (w := w) rBase rT rG rT2
    (by decide) (by decide) (by decide) s13 _ G (L + 1) hB13 ((F13.1 _ (by decide)).trans hG)
    hT13 (by rw [Nat.zero_add]; omega)
  have F14 : FrA SB s s14 := F13.trans (hF14.mono (by rintro q (rfl | rfl) <;> decide))
  refine ⟨s14, _, .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5 (.seq he6 (.seq he7
    (.seq he8 (.seq he9 (.seq he10 (.seq he11 (.seq he12 (.seq he13 he14)))))))))))),
    ⟨?_, F14⟩, ?_⟩
  · rw [hv14, e_lo, Nat.zero_add]
  · omega

def setupInt : Prog NR := .seq expo (.seq pows (.seq base (.op (.clr (rg 64)))))

abbrev SI (q : Reg) : Prop := 80 ≤ q.val ∨ q = rg 64

theorem SI_ge : ∀ q : Reg, SI q → 64 ≤ q.val := by
  rintro q (h | rfl)
  · omega
  · decide

theorem setupInt_spec (s : St NR) (G b L sl j : ℕ) (h1 : s.reg (rg 1) = b)
    (h2 : s.reg (rg 2) = L) (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (hG : s.reg rG = G) (hG1 : 1 ≤ G) (hwM : 2 ^ (256 * b + 130) < 2 ^ w)
    (hlo : lo G b L sl j < 2 ^ w) (hLw : L + 1 < 2 ^ w) :
    Terminates x w setupInt s
      (fun s' => s'.reg rE = EE b ∧ s'.reg rWp = WW b ∧ s'.reg rBlk = EE b * WW b ∧
        s'.reg rBase = lo G b L sl j ∧ s'.reg (rg 64) = 0 ∧ FrA SI s s')
      (520 + (1152 * b + 410) +
        (3 * ((sl - 1) + ((sl - 1) * b + (j - 1)) + (L + 1)) + 768 * b + 420) + 1) := by
  have hw1 : 2 ^ (256 * b + 128) < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hwM
  have hw0 : 128 * b + 128 < 2 ^ w :=
    lt_trans (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by omega : 128 * b + 128 ≤ 256 * b + 130))) hwM
  obtain ⟨s1, t1, he1, ⟨hX2, hX3, hF1⟩, ht1⟩ := expo_spec (x := x) (w := w) s b h1 hw0
  obtain ⟨s2, t2, he2, ⟨hE, hWp, hBlk, hF2⟩, ht2⟩ := pows_spec (x := x) (w := w) s1 b hX2 hX3 hw1
  have r2 : ∀ q : Reg, ¬ SX q → ¬ SP q → s2.reg q = s.reg q := fun q h h' => by
    rw [hF2.1 q h', hF1.1 q h]
  obtain ⟨s3, t3, he3, ⟨hBase, hF3⟩, ht3⟩ := base_spec (x := x) (w := w) s2 G b L sl j
    ((r2 _ (by decide) (by decide)).trans h1) ((r2 _ (by decide) (by decide)).trans h2)
    ((r2 _ (by decide) (by decide)).trans h4) ((r2 _ (by decide) (by decide)).trans h5)
    ((r2 _ (by decide) (by decide)).trans hG) (by rw [hF2.1 _ (by decide), hX2])
    (by rw [hF2.1 _ (by decide), hX3]) hG1 hlo hLw
  obtain ⟨s4, he4, hv4, hF4⟩ := st_clr (x := x) (w := w) (rg 64) s3
  refine ⟨s4, t1 + (t2 + (t3 + 1)), .seq he1 (.seq he2 (.seq he3 he4)),
    ⟨?_, ?_, ?_, ?_, hv4, ?_⟩, by omega⟩
  · rw [hF4.1 _ (by decide), hF3.1 _ (by decide), hE]
  · rw [hF4.1 _ (by decide), hF3.1 _ (by decide), hWp]
  · rw [hF4.1 _ (by decide), hF3.1 _ (by decide), hBlk]
  · rw [hF4.1 _ (by decide), hBase]
  · exact (((hF1.mono (by rintro q (rfl | rfl | rfl | rfl) <;> decide)).trans
      (hF2.mono (by rintro q (rfl | rfl | rfl | rfl) <;> decide))).trans
      (hF3.mono (by rintro q (rfl | rfl | rfl | rfl) <;> decide))).trans
      (hF4.mono (fun q h => Or.inr h))

def setupTop : Prog NR :=
  .seq (.op (.clr rBase)) (.seq (addTimes rBase rT rG (rg 4)) (.seq (.op (.mov rX (rg 1)))
  (.seq (.op (.inc rX)) (.seq (pow2 (rg 65) rX) (.seq (.op (.dec (rg 65)))
  (.seq (shlBy (rg 65) rT rX) (.seq (pow2 (rg 66) (rg 1)) (.op (.clr (rg 64))))))))))

abbrev ST (q : Reg) : Prop :=
  q = rBase ∨ q = rT ∨ q = rX ∨ q = rg 65 ∨ q = rg 66 ∨ q = rg 64

theorem ST_ge : ∀ q : Reg, ST q → 64 ≤ q.val := by
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem setupTop_spec (s : St NR) (G b sl : ℕ) (h1 : s.reg (rg 1) = b)
    (h4 : s.reg (rg 4) = sl) (hG : s.reg rG = G) (hw : sl * G < 2 ^ w)
    (hw2 : 2 ^ (2 * b + 2) < 2 ^ w) :
    Terminates x w setupTop s
      (fun s' => s'.reg rBase = sl * G ∧ s'.reg (rg 65) = (2 ^ (b + 1) - 1) * 2 ^ (b + 1) ∧
        s'.reg (rg 66) = 2 ^ b ∧ s'.reg (rg 64) = 0 ∧ FrA ST s s')
      (3 * sl + 9 * b + 40) := by
  have hwb1 : 2 ^ (b + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hw2
  have hwb : 2 ^ b < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hw2
  have hb1 : b + 1 < 2 ^ w := lt_trans Nat.lt_two_pow_self hwb1
  have hsq : 2 ^ (b + 1) * 2 ^ (b + 1) = 2 ^ (2 * b + 2) := by
    rw [← pow_add]; congr 1; ring
  obtain ⟨s1, he1, hv1, hF1⟩ := st_clr (x := x) (w := w) rBase s
  have F1 : FrA ST s s1 := hF1.mono (by rintro q rfl; decide)
  obtain ⟨s2, t2, he2, ⟨hv2, hF2⟩, ht2⟩ := addTimes_spec (x := x) (w := w) rBase rT rG (rg 4)
    (by decide) (by decide) (by decide) s1 0 G sl hv1 ((F1.1 _ (by decide)).trans hG)
    ((F1.1 _ (by decide)).trans h4) (by rw [Nat.zero_add]; exact hw)
  have F2 : FrA ST s s2 := F1.trans (hF2.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s3, he3, hv3, hF3⟩ := st_mov (x := x) (w := w) rX (rg 1) s2
  have F3 : FrA ST s s3 := F2.trans (hF3.mono (by rintro q rfl; decide))
  obtain ⟨s4, he4, hv4, hF4⟩ := st_inc (x := x) (w := w) rX s3 (by
    rw [hv3, F2.1 _ (by decide), h1]; exact hb1)
  have F4 : FrA ST s s4 := F3.trans (hF4.mono (by rintro q rfl; decide))
  have hX4 : s4.reg rX = b + 1 := by rw [hv4, hv3, F2.1 _ (by decide), h1]
  obtain ⟨s5, t5, he5, ⟨hv5, hF5⟩, ht5⟩ := pow2_spec (x := x) (w := w) (rg 65) rX (by decide)
    (by decide) s4 (b + 1) hX4 hwb1
  have F5 : FrA ST s s5 := F4.trans (hF5.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s6, he6, hv6, hF6⟩ := st_dec (x := x) (w := w) (rg 65) s5
  have F6 : FrA ST s s6 := F5.trans (hF6.mono (by rintro q rfl; decide))
  have hX6 : s6.reg rX = b + 1 := by rw [hF6.1 _ (by decide), hF5.1 _ (by decide), hX4]
  obtain ⟨s7, t7, he7, ⟨hv7, hF7⟩, ht7⟩ := shlBy_spec (x := x) (w := w) (rg 65) rT rX (by decide)
    s6 (2 ^ (b + 1) - 1) (b + 1) (by rw [hv6, hv5]) hX6 (by
      have h := Nat.mul_le_mul_right (2 ^ (b + 1)) (Nat.sub_le (2 ^ (b + 1)) 1)
      rw [hsq] at h
      omega)
  have F7 : FrA ST s s7 := F6.trans (hF7.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s8, t8, he8, ⟨hv8, hF8⟩, ht8⟩ := pow2_spec (x := x) (w := w) (rg 66) (rg 1) (by decide)
    (by decide) s7 b ((F7.1 _ (by decide)).trans h1) hwb
  have F8 : FrA ST s s8 := F7.trans (hF8.mono (by rintro q (rfl | rfl) <;> decide))
  obtain ⟨s9, he9, hv9, hF9⟩ := st_clr (x := x) (w := w) (rg 64) s8
  have F9 : FrA ST s s9 := F8.trans (hF9.mono (by rintro q rfl; decide))
  refine ⟨s9, _, .seq he1 (.seq he2 (.seq he3 (.seq he4 (.seq he5 (.seq he6 (.seq he7
    (.seq he8 he9))))))), ⟨?_, ?_, ?_, hv9, F9⟩, ?_⟩
  · rw [hF9.1 _ (by decide), hF8.1 _ (by decide), hF7.1 _ (by decide), hF6.1 _ (by decide),
      hF5.1 _ (by decide), hF4.1 _ (by decide), hF3.1 _ (by decide), hv2, Nat.zero_add]
  · rw [hF9.1 _ (by decide), hF8.1 _ (by decide), hv7]
  · rw [hF9.1 _ (by decide), hv8]
  · omega

/-! ### The program -/

def mainProg (PL PC : Prog NR) : Prog NR :=
  .seq readG (.ite (.lt (rg 1) (rg 5))
    (.seq setupTop (forUp (rg 64) rG (topBody PL)))
    (.seq setupInt (forUp (rg 64) rG (gBody PL PC))))

theorem main_spec {PL PC : Prog NR} {cL kL cC kC : ℕ} (hL : LBOK PL cL kL)
    (hC : CCOK PC cC kC) (pre : List Bool) (I : Instance) (hV : I.Valid) (b L w : ℕ)
    (hb : 1 ≤ b) (sl j : ℕ) (post : Bool) (hsl : 1 ≤ sl) (hslL : sl ≤ L) (hj : 1 ≤ j)
    (hjb : j ≤ b + 1) (s : St NR) (hcs : CoreState pre I b L w (cL + cC + 400) s)
    (h4 : s.reg (rg 4) = sl) (h5 : s.reg (rg 5) = j)
    (h6 : s.reg (rg 6) = if post then 1 else 0) :
    Terminates (pre ++ I.encode) w (mainProg PL PC) s
      (fun s' => PrimPost I b L (ordAlg b) (if post then .post sl j else .pre sl j) s s' ∧
        CoreState pre I b L w (cL + cC + 400) s')
      (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ (5 * (kL + kC + 300))) := by
  have hG1 : 1 ≤ I.gates.length := by have := hV.1; omega
  have hGn : I.gates.length + 2 ≤ (pre ++ I.encode).length := by
    have := (shape2 pre I).2.ulen; omega
  obtain ⟨hok, h0, h1, h2, h3, hih, hch, hsz, hwc⟩ := id hcs
  have hwf := width_facts (pre ++ I.encode).length b L w I.gates.length hb (by omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hwc)
  have hMpos : 0 < 2 ^ (256 * b + 130) := by positivity
  have hszw : (Layout.mk I.gates.length b L).size < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hGw : I.gates.length < 2 ^ w := by omega
  have hwM : 2 ^ (256 * b + 130) < 2 ^ w := by omega
  have hw128 : 2 ^ (128 * b) < 2 ^ w :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hwM
  have hLG : (L + 1) * I.gates.length ≤ (Layout.mk I.gates.length b L).size :=
    Nat.le_add_right _ _
  obtain ⟨hM100, hBM, hCM, hSM, hWM, hEM, hGM, hmkM, hsuM, hrdM⟩ :=
    basics (pre ++ I.encode).length b L I.gates.length kL kC hGn hb
  obtain ⟨s1, t1, he1, hG, hF1, hok1, hih1, ht1⟩ :=
    readG_spec pre I _ rfl (by omega) s hok hih h3
  have r1 : ∀ q : Reg, q.val < 64 → s1.reg q = s.reg q := fun q hq =>
    hF1.1 q (fun h => by unfold Scr at h; omega)
  have hcs1 : CoreState pre I b L w (cL + cC + 400) s1 :=
    cs_frame hcs hok1 (fun q hq => r1 q (by omega)) hih1 (by rw [hF1.2.2.2]; exact hch)
      (by rw [hF1.2.1])
  have e1 : s1.reg (rg 1) = b := (r1 _ (by decide)).trans h1
  have e2 : s1.reg (rg 2) = L := (r1 _ (by decide)).trans h2
  have e4 : s1.reg (rg 4) = sl := (r1 _ (by decide)).trans h4
  have e5 : s1.reg (rg 5) = j := (r1 _ (by decide)).trans h5
  rw [pow_mul']
  by_cases hjt : b < j
  · have hjeq : j = b + 1 := by omega
    subst hjeq
    have hcond : Cond.eval (pre ++ I.encode) (.lt (rg 1) (rg 5)) s1 = true := by
      simp [Cond.eval, e1, e5]
    have hGL : sl * I.gates.length + I.gates.length ≤ (L + 1) * I.gates.length := by
      have q1 : (sl + 1) * I.gates.length ≤ (L + 1) * I.gates.length :=
        Nat.mul_le_mul_right _ (by omega)
      have q2 : (sl + 1) * I.gates.length = sl * I.gates.length + I.gates.length := by ring
      omega
    obtain ⟨s2, t2, he2, ⟨hBase, h65, h66, h64, hF2⟩, ht2⟩ :=
      setupTop_spec (x := pre ++ I.encode) (w := w) s1 I.gates.length b sl e1 e4 hG (by omega)
        (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hwM)
    have hcs2 : CoreState pre I b L w (cL + cC + 400) s2 :=
      cs_frA hcs1 hF2 (fun q h => by have := ST_ge q h; omega) (he2.regOK hok1)
    have r2 : ∀ q : Reg, q.val < 64 → s2.reg q = s.reg q := fun q hq => by
      rw [hF2.1 q (fun h => by have := ST_ge q h; omega), r1 q hq]
    have hcat2 : s2.cat = s.cat := by rw [hF2.2.1, hF1.2.1]
    have hinv2 : Inv s.cat s2.cat (TTop I b L s.cat sl post) (sl * I.gates.length) := by
      rw [hcat2]
      refine inv_jump (inv_zero _ _) (Nat.zero_le _) ?_
      rintro a - h ⟨β, g, hg, he, -⟩
      omega
    obtain ⟨s3, t3, he3, ⟨hcs3, hfr3, hout3, hinv3⟩, ht3⟩ :=
      topLoop_spec hL hV hb (by omega) post hsl hslL s.cat s2 hcs2
        ((r2 _ (by decide)).trans h4) ((r2 _ (by decide)).trans h5)
        ((r2 _ (by decide)).trans h6) (by rw [hF2.1 _ (by decide), hG]) hBase
        (by rw [h65, code_univ]) (by rw [h66, stc_univ b hb]) h64 hinv2 hszw hw2 hGw
    have hgood := inv_all hinv3 (by
      rintro a β ⟨g, hg, he, -⟩
      omega)
    obtain ⟨p1, p2, p3⟩ := tape_post_top I b L sl post s.cat s3.cat hsl hslL hgood
    have hex : Exec (pre ++ I.encode) w (mainProg PL PC) s s3 (t1 + ((t2 + t3) + 1)) :=
      .seq he1 (.iteT hcond (.seq he2 he3))
    refine ⟨s3, _, hex, ⟨?_, hcs3⟩, ?_⟩
    · unfold PrimPost
      exact ⟨p1, p2, p3, hex.catLen, by rw [hout3, hF2.2.2.1, hF1.2.2.1], fun q hq => by
        rw [hfr3 q (by omega) (by unfold Stop; omega), r2 q hq]⟩
    · exact time_top _ _ _ (I.gates.length + 1) _ _ t1 t2 t3 hM100 hBM hSM hGM hsuM hrdM ht1
        (le_trans ht2 (by
          have : 3 * sl ≤ 3 * L := by omega
          omega)) ht3
  · have hjb' : j ≤ b := by omega
    have hcond : Cond.eval (pre ++ I.encode) (.lt (rg 1) (rg 5)) s1 = false := by
      simp [Cond.eval, e1, e5]; omega
    have hasz := addr_le_size (G := I.gates.length) hsl hslL hj hjb'
    have ha0 := addr_g_le (G := I.gates.length) (b := b) (L := L) (sl := sl) (j := j)
      (Nat.zero_le I.gates.length)
    rw [addr_zero] at ha0
    have hL1 : L + 1 ≤ (L + 1) * I.gates.length := Nat.le_mul_of_pos_right _ hG1
    obtain ⟨s2, t2, he2, ⟨hE, hWp, hBlk, hBase, h64, hF2⟩, ht2⟩ :=
      setupInt_spec (x := pre ++ I.encode) (w := w) s1 I.gates.length b L sl j e1 e2 e4 e5 hG
        hG1 hwM (by omega) (by omega)
    have hcs2 : CoreState pre I b L w (cL + cC + 400) s2 :=
      cs_frA hcs1 hF2 (fun q h => by have := SI_ge q h; omega) (he2.regOK hok1)
    have r2 : ∀ q : Reg, q.val < 64 → s2.reg q = s.reg q := fun q hq => by
      rw [hF2.1 q (fun h => by have := SI_ge q h; omega), r1 q hq]
    have hcat2 : s2.cat = s.cat := by rw [hF2.2.1, hF1.2.1]
    have hinv2 : Inv s.cat s2.cat (TInt I b L s.cat sl j post)
        (addr I.gates.length b L sl j 0 0 0) := by
      rw [hcat2]
      refine inv_jump (inv_zero _ _) (Nat.zero_le _) ?_
      rintro a - h ⟨β, hT⟩
      have := TInt_ge hT
      omega
    obtain ⟨s3, t3, he3, ⟨hcs3, hfr3, hout3, hinv3⟩, ht3⟩ :=
      gLoop_spec hL hC hV hb (by omega) (by omega) post hsl hslL hj hjb' s.cat s2 hcs2
        ((r2 _ (by decide)).trans h4) ((r2 _ (by decide)).trans h5)
        ((r2 _ (by decide)).trans h6) (by rw [hF2.1 _ (by decide), hG]) hE hWp hBlk
        (by rw [hBase, addr_zero]) h64 hinv2 hszw hw2 hw128 hGw
    have hgood := inv_all hinv3 (fun a β hT => TInt_lt hb hT)
    obtain ⟨p1, p2, p3⟩ := tape_post_int I b L hb sl j post s.cat s3.cat hsl hslL hj hjb' hgood
    have hex : Exec (pre ++ I.encode) w (mainProg PL PC) s s3 (t1 + ((t2 + t3) + 1)) :=
      .seq he1 (.iteF hcond (.seq he2 he3))
    refine ⟨s3, _, hex, ⟨?_, hcs3⟩, ?_⟩
    · unfold PrimPost
      exact ⟨p1, p2, p3, hex.catLen, by rw [hout3, hF2.2.2.1, hF1.2.2.1], fun q hq => by
        rw [hfr3 q (by omega) (by unfold Sg; omega), r2 q hq]⟩
    · exact time_int _ _ _ _ (WW b + 1) (EE b + 1) (I.gates.length + 1) (tMk b) _ _ t1 t2 t3
        hM100 hBM hCM hSM hWM hEM hGM hmkM hsuM hrdM ht1
        (le_trans ht2 (su_bound b L sl j hsl hslL hj hjb')) ht3

end CatalyticNC2.SolPrimAdd

theorem solution :
    ∃ (ord : (b : ℕ) → Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
      (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      (∀ b, IsBalancedSystem (ord b)) ∧
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (sl j : ℕ) (post : Bool), 1 ≤ sl → sl ≤ L → 1 ≤ j → j ≤ b + 1 →
            ∀ s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR,
              CoreState pre I b L w c s →
              s.reg (CatalyticMatching.Impl.rg 4) = sl →
              s.reg (CatalyticMatching.Impl.rg 5) = j →
              s.reg (CatalyticMatching.Impl.rg 6) = (if post then 1 else 0) →
              CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
                (fun s' =>
                  PrimPost I b L (ord b) (if post then .post sl j else .pre sl j) s s' ∧
                  CoreState pre I b L w c s')
                (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by
  obtain ⟨PL, cL, kL, hL⟩ := CatalyticNC2.SolPrimAdd.lb_ok
  obtain ⟨PC, cC, kC, hC⟩ := CatalyticNC2.SolPrimAdd.cc_ok
  exact ⟨ordAlg, CatalyticNC2.SolPrimAdd.mainProg PL PC, cL + cC + 400, 5 * (kL + kC + 300),
    fun b => ordC_balanced _ _,
    fun pre I hV b L w hb sl j post hsl hslL hj hjb s hcs h4 h5 h6 =>
      CatalyticNC2.SolPrimAdd.main_spec hL hC pre I hV b L w hb sl j post hsl hslL hj hjb s hcs
        h4 h5 h6⟩
