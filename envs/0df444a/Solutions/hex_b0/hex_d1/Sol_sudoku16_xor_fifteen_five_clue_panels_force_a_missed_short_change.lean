-- Prove2me | solution 1 for sudoku16_xor_fifteen_five_clue_panels_force_a_missed_short_change
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T11:16:00.543445+00:00
-- url     : https://prove2.me/submissions/01c7793e-1583-4250-a494-157ae4fb8e2a

import Theorems.hex_37.hex_66.Thm_sudoku16_xor_fifteen_panel_initial_constraints_are_inconsistent
import Definitions.hex_4b.hex_70.Def_sudoku16_xor_fifteen_panel_clause_satisfied
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Std
import Theorems.hex_ba.hex_50.Thm_sudoku16_xor_avoiding_any_of_the_1504_short_changes_gives_an_alternative
set_option maxHeartbeats 0
set_option maxRecDepth 8192
section

namespace Sudoku81.Plain

def literal (p : Nat → Prop) (i : Nat) : Prop := if i < 256 then p i else ¬p (i-256)
def Opp (i : Nat) := (i+256)%512
def Holds (p : Nat → Prop) (c : Nat) : Prop := ∃ i < 512, c.testBit i = true ∧ literal p i
def Excluded (p : Nat → Prop) (f : Nat) : Prop := ∀ i < 512, f.testBit i = true → ¬literal p i

def verifyLine (get : Nat → Nat) (id falseBits : Nat) : List Nat → Bool
  | [] => false
  | z::zs =>
    let ref := z/513
    let op := z%513
    let c := get ref
    if ref >= id then false else
    if op = 512 then c &&& falseBits == c else
    let updated := falseBits ||| (1 <<< op)
    if c &&& updated == c then
      verifyLine get id (falseBits ||| (1 <<< ((op+256)%512))) zs
    else false

private theorem single (v i : Nat) :
    ((1 : Nat) <<< v).testBit i = true ↔ i = v := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp only [decide_eq_true_eq]
  omega

private theorem included {c f i : Nat} (h : c &&& f = c) (bit : c.testBit i = true) :
    f.testBit i = true := by
  have eq := congrArg (fun x : Nat => x.testBit i) h
  simpa [Nat.testBit_and,bit] using eq

private theorem opposite {p : Nat → Prop} {i : Nat} (h : i < 512) :
    literal p i → ¬ literal p (Opp i) := by
  by_cases lo : i < 256
  · have eq : Opp i = i+256 := Nat.mod_eq_of_lt (by omega)
    simp [literal,lo,eq,show ¬i + 256 < 256 by omega]
  · have eq : Opp i = i-256 := by unfold Opp; omega
    have ll : i-256 < 256 := by omega
    simp [literal,lo,eq,ll]

theorem verifyLine_sound (get : Nat → Nat) (id : Nat) (p : Nat → Prop)
    (sources : ∀ j < id, Holds p (get j)) (code : List Nat) (f : Nat)
    (ex : Excluded p f) (ok : verifyLine get id f code = true) : False := by
  induction code generalizing f with
  | nil => simp [verifyLine] at ok
  | cons z zs ih =>
    by_cases earlier : z/513 < id
    · obtain ⟨i,hi,bit,truth⟩ := sources _ earlier
      simp only [verifyLine,if_neg (Nat.not_le_of_lt earlier)] at ok
      by_cases last : z%513 = 512
      · simp only [if_pos last,beq_iff_eq] at ok
        exact ex _ hi (included ok bit) truth
      · simp only [if_neg last] at ok
        split at ok
        next subset =>
          have h := included (beq_iff_eq.mp subset) bit
          rw [Nat.testBit_or,Bool.or_eq_true] at h
          rcases h with prior | just
          · exact ex i hi prior truth
          obtain rfl := (single _ _).mp just
          apply ih _ _ ok
          intro j hj flagged
          rw [Nat.testBit_or,Bool.or_eq_true] at flagged
          rcases flagged with old | newBit
          · exact ex j hj old
          · rw [(single _ _).mp newBit]
            exact opposite hi truth
        next => contradiction
    · simp [verifyLine,Nat.le_of_not_gt earlier] at ok

theorem step (get : Nat → Nat) (id : Nat) (p : Nat → Prop)
    (sources : ∀ j < id, Holds p (get j)) (code : List Nat)
    (ok : verifyLine get id (get id) code = true) : Holds p (get id) := by
  apply Classical.byContradiction
  intro hn
  exact verifyLine_sound get id p sources code _ (fun i hi hbit h => hn ⟨i,hi,hbit,h⟩) ok

def checkRows (get : Nat → Nat) (start : Nat) : List (List Nat) → Bool
  | [] => true
  | hs :: tail => verifyLine get start (get start) hs && checkRows get (start+1) tail

theorem extend (get : Nat → Nat) (p : Nat → Prop) (rows : List (List Nat)) (start : Nat)
    (before : ∀ j < start, Holds p (get j)) (ok : checkRows get start rows = true) :
    ∀ j < start + rows.length, Holds p (get j) := by
  induction rows generalizing start with
  | nil => simpa using before
  | cons r rs ih =>
    simp only [checkRows,Bool.and_eq_true] at ok
    have next : ∀ j < start + 1, Holds p (get j) := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact before j h
      · exact step get _ p before r ok.1
    intro j hj
    exact ih (start+1) next ok.2 j (by simp at hj; omega)

theorem zero_false (p : Nat → Prop) : ¬ Holds p 0 := by
  rintro ⟨i,_,h,_⟩
  simp at h

end Sudoku81.Plain

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192


namespace Xor84Packed
open Sudoku81.Plain

def unpack (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => (w % (2^bits)) :: unpack bits n (w >>> bits)

def span (P : Nat → Prop) (s : Nat) : Nat → Prop
  | 0 => P s
  | n+1 => span P s n ∧ span P (s + 2^n) n

def check (p : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => p s
  | n+1 => check p s n && check p (s + 2^n) n

theorem checked (p : Nat → Bool) (s depth : Nat) (h : check p s depth = true) :
    span (fun i => p i = true) s depth := by
  induction depth generalizing s with
  | zero => exact h
  | succ n ih =>
    change (_ && _) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨ih _ h.1, ih _ h.2⟩

theorem lookup (P : Nat → Prop) (s depth i : Nat) (h : span P s depth)
    (lo : s ≤ i) (hi : i < s+2^depth) : P i := by
  induction depth generalizing s with
  | zero =>
    simp at hi
    have eq : i = s := by omega
    subst i
    exact h
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases q : i < s+2^n
    · exact ih s h.1 lo q
    · exact ih _ h.2 (by omega) (by omega)

theorem refutation (get : Nat → Nat) (hints : Nat → List Nat) (start last : Nat)
    (endClause : get last=0)
    (checks : ∀ i, start ≤ i → i ≤ last → verifyLine get i (get i) (hints i) = true)
    (p : Nat → Prop) (base : ∀ i < start, Holds p (get i)) : False := by
  have allRows (i : Nat) (le : i ≤ last) : Holds p (get i) := by
    refine Nat.strongRecOn (motive := fun n => n ≤ last → Holds p (get n)) i ?_ le
    intro n ih bound
    by_cases source : n < start
    · exact base n source
    · exact step get n p (fun j hj => ih j hj (by omega)) (hints n) (checks n (by omega) bound)
  have fail := allRows last (Nat.le_refl _)
  rw [endClause] at fail
  exact zero_false _ fail

end Xor84Packed
end

section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
namespace Xor84Fifteen
open Sudoku81.Plain
def sourceClause (i : Nat) := (if i<4096 then Xor84Case.clause0 i else (if i<8192 then Xor84Case.clause4096 i else Xor84Case.clause8192 i))
private def five0 (j : Nat) : Nat := (if j<8 then (if j<4 then (if j<2 then (if j<1 then 0xffffffffffffffffc0000000 else 0xffffffffff0000003ffffff0) else (if j<3 then 0xffffc00000fffffc3fffff0f else 0x3ffff0ffffc3fffff0ff)) else (if j<6 then (if j<5 then 0xff003fc00cffff3bbfffceef else 0xff003fc3fffcf77fff3ddf) else (if j<7 then 0xfefeffbfbffc02aeff00abbc else 0xfdfdff7f7f03f15dc0fc5773))) else (if j<12 then (if j<10 then (if j<9 then 0xfbbefefbf80aa6fefbfdfe else 0xfbf7fdc02ef7efff80f6576b) else (if j<11 then 0xf7007bfdfd03d559fdeffef7 else 0xefefc03bd7efbfff7b01ab9d)) else (if j<14 then (if j<13 then 0xdfdfc037d703755d77dfffd7 else 0xbf0077effddefffbef01aabd) else (if j<15 then 0xbfafdffbbdfff7c0be557b else 0x7f7fdfc02e7c0aae9f7fffee))))
private def five1 (j : Nat) : Nat := (if j<8 then (if j<4 then (if j<2 then (if j<1 then 0x3fffffff else 0xffffffc000000f) else (if j<3 then 0x3fffff000003c00000f0 else 0xffffc0000f00003c00000f00)) else (if j<6 then (if j<5 then 0xffc03ff30000c440003110 else 0xff00ffc03c0003088000c220) else (if j<7 then 0x10100404003fd5100ff5443 else 0x202008080fc0ea23f03a88c))) else (if j<12 then (if j<10 then (if j<9 then 0xff0441010407f55901040201 else 0x408023fd10810007f09a894) else (if j<11 then 0x8ff840202fc2aa602100108 else 0x10103fc42810400084fe5462)) else (if j<14 then (if j<13 then 0x20203fc828fc8aa288200028 else 0x40ff88100221000410fe5542) else (if j<15 then 0xff405020044200083f41aa84 else 0x8080203fd183f55160800011))))
private def six0 (j : Nat) : Nat := (if j<8 then (if j<4 then (if j<2 then (if j<1 then 0x777735efbfdeefa525aff5d77f6f293fffbed5afd555fddf9dffdffb9efdedbffcefe7ffbf7ff9ee739a3df74777380808f73c7004f3892eefab5dfebdd49ff55554045715479e545c0222139ce68eefa35ed526bbfdfd7d5551c4045440444455cf3b9ce68ffe7ef9effb9ce68ff9fbfdee8f24a6699adb else 0xddddfbdf79addf5fd7d549addefefebeab5dffd5266633af5a8008675d0109257ad515564045459d6b55004424ddf7ffefeebbefefeb6dbdffffbaa93bff556a66ffeffeffb75dfb7bf7b93f5ad54ddf5fbdffd7779a525affedbff7fb7df727ffbeb75ad545515975d5675ad5454501008844b6d5555492) else (if j<3 then 0xbbbbc9fbf7effacaca4ffb6bbfd7d65dfedfaa4feeaac8102177b59020fa924a810acaa93eaab2408420bbaa92bbfddfd5fff7fbdafef6dfd7549fff7fab2fdaaaffdafdbfeffbfef6ed54abf7bb2ffacc9faac93f7efef6fffb6feafefbaa92ff6feff7bb2aaca4820a9021082ab2f6bb552a492aaaab6d else 0xeeeef7f7ee1ff53fbf3aa61eefbffdfb543f7f3a9999f7fff7ef73effbf676dfffbfbffcfd9fef3fdeec779989eec3b7b3004187b904124fbefe7f54df7efa8599abb9a86a9820a9a1dccc6421081ff53f7f7fbcfee1a9a1aaa61bd9a9b79989aa104021081ffbf3ffbfcff7bb1fefee773319db59966524)) else (if j<6 then (if j<5 then 0xebebefbec77bbcfe780f9efeb595f3c1400b200e7b80ef7eef7ee1dee0effe0a970e7a802b899e0b80002e7878ebefff7f5dc1df70ddfe0bfffdf7f3d7f9efbff8ff7ffbfe7af7e7efbbc3c2ef78fbbcfefbfe7bec77e780a99e0ab8e7ae7878a005c2e0000fe7efef7fbeef78ff9edfeef0f0c73f8e031c else 0xbebede71fef773f9fef87e0bebfbcfdffdf7fef9fbf8def1e1fdffbdf79e31cfef79fbfbf7fe7ef7bde3de07f8bedff4f1bbefbeff3c31c710400f4fce27e80380aaf08029f9e09f80783fc1e0000773fde721f81fef9feffe7eff7f9f9e07f8fefbddef78fa9f809e0801e0000a7ebc1e0ff0f8380fe3e0) else (if j<7 then 0x7d7dbf0fddff0ff7f9f601f7d8680036b3f0d9f00407bfec1fdbef7fef41ce3560f00567d07601f07c1fc100077dbf6a0fffdf7df783ce3f7db3ffbffedff67c7ffdf767f7ffef7f9f07ffdc1f07ff0ffbf0d807fddf7f9f5601f5070041000759f83c1f07ff7f9ffef67c1f07fdff7dc1fff738c071fce3 else 0xd7d77efc3bf0fff007f1fffd77ffbfef8fefc7f7fc7f7ffbfeb81efc1f3fc1ffdff7ff1fcff1fff003ffc0ffffd77ef9fef83efc0f7fc1f0eb8fe08021c011fc07540f1fd0041f007f00003c00fff0fff7efc7ffc3bf007ff1fffcff7fc0ffffc7f7fc00fff5007f41f1fc00fff40103c0000f07c7f01c1f))) else (if j<12 then (if j<10 then (if j<9 then 0xfcfcfe03f800000ffff0000fcff87ffe7fe03ff003ffffe7ff87fe03ff003ffc3ff000ffc000000fffffc00000fcffe7ff87fe03ff003ffff87ffe7fe03ff003ffc3ff000ffc000000fffffc00000fffffe03fffff80ffffcffff3ff003fffff3ff003fffffcffff3ff003fffff3ff003fffffffc00ffc00 else 0xf3f301fc07f00000000fffff3fe7ffe1ffe0000ffffffe1ffe7ffe0000fffff3000ffc003ff0000000003ffffff3fe1ffe7ffe0000ffffffe7ffe1ffe0000fffff3000ffc003ff0000000003fffffffff01fffffc07fffff3ffff000ffffffff000ffffffff3ffff000ffffffff000ffffffff003ff003ff) else (if j<11 then 0xcfcffffc000ffffffffffffcf01fffe0001fffffffff01fffe0001fffffffff0fffffc00000fffffffffffffffcf01fffe0001fffffffff01fffe0001fffffffff0fffffc00000fffffffffffffff0000fffffffc000000000000fffffffffff0000000000000000fffffffffff00000000000fffff00000 else 0x3f3f0003fffffffffffffff3f000001fffffffffffff000001fffffffffffff0000003ffffffffffffffffffff3f000001fffffffffffff000001fffffffffffff0000003ffffffffffffffffffff000000000003fffffff0000000000000000fffffffffff0000000000000000fffffffffff00000fffff)) else (if j<14 then (if j<13 then 0xff00fffffffffffffffffff00fffffffffffffffffff0000000000000000000fffffffffffffffffffffffffff00fffffffffffffffffff0000000000000000000fffffffffffffffffffffffffff0000000000000000000fffffffffffffffffffffffffff000000000000000000000000000ffffffffff else 0xfffffffffffffffffffff000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffff) else (if j<15 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))))
private def six1 (j : Nat) : Nat := (if j<8 then (if j<4 then (if j<2 then (if j<1 then 0x8888ca104021105ada500a288090d6c000412a502aaa0220620020046102124003101800408006118c65c208b888c7f7f708c38ffb0c76d11054a201422b600aaaabfba8eab861aba3fdddec631971105ca12ad944020282aaae3bfbabbfbbbbaa30c463197001810610046319700604021170db59966524 else 0x22220420865220a0282ab6522101014154a2002ad999cc50a57ff798a2fef6da852aeaa9bfbaba6294aaffbbdb220800101144101014924200004556c400aa95990010010048a204840846c0a52ab220a04200288865ada500124008048208d8004148a52abaaea68a2a98a52ababafeff77bb492aaaab6d) else (if j<3 then 0x444436040810053535b00494402829a2012055b0115537efde884a6fdf056db57ef53556c1554dbf7bdf44556d4402202a0008042501092028ab60008054d02555002502401004010912ab540844d00533605536c0810109000490150104556d0090100844d5535b7df56fdef7d54d0944aad5b6d5555492 else 0x1111080811e00ac040c559e110400204abc080c56666080008108c100409892000404003026010c02113886676113c484cffbe7846fbedb0410180ab2081057a665446579567df565e23339bdef7e00ac0808043011e565e5559e4265648667655efbfdef7e0040c0040300844e0101188cce624a6699adb)) else (if j<6 then (if j<5 then 0x141410413884430187f061014a6a0c3ebff4dff1847f108110811e211f1001f568f1857fd47661f47fffd1878714100080a23e208f2201f40002080c28061040070080040185081810443c3d10870443010401841388187f5661f547185187875ffa3d1ffff018101080411087006120110f0f38c071fce3 else 0x4141218e01088c06010781f414043020020801060407210e1e0200420861ce301086040408018108421c21f80741200b0e44104100c3ce38efbff0b031d817fc7f550f7fd6061f607f87c03e1ffff88c0218de07e0106010018100806061f807010422108705607f61f7fe1ffff58143e1f00f07c7f01c1f) else (if j<7 then 0x828240f02200f0080609fe082797ffc94c0f260ffbf84013e024108010be31ca9f0ffa982f89fe0f83e03efff8824095f0002082087c31c0824c004001200983800208980800108060f80023e0f800f0040f27f802208060a9fe0af8ffbefff8a607c3e0f8008060010983e0f80200823e0008c73f8e031c else 0x28288103c40f000ff80e00028800401070103808038080040147e103e0c03e00200800e0300e000ffc003f00002881060107c103f0803e0f14701f7fde3fee03f8abf0e02ffbe0ff80ffffc3ff000f00081038003c40ff800e000300803f0000380803ff000aff80be0e03ff000bfefc3ffff0f8380fe3e0))) else (if j<12 then (if j<10 then (if j<9 then 0x30301fc07fffff0000ffff030078001801fc00ffc000018007801fc00ffc003c00fff003ffffff000003fffff030018007801fc00ffc000078001801fc00ffc003c00fff003ffffff000003fffff000001fc000007f000030000c00ffc00000c00ffc0000030000c00ffc00000c00ffc00000003ff003ff else 0xc0cfe03f80ffffffff00000c018001e001ffff0000001e0018001ffff00000cfff003ffc00fffffffffc000000c01e0018001ffff00000018001e001ffff00000cfff003ffc00fffffffffc000000000fe000003f800000c0000fff00000000fff00000000c0000fff00000000fff00000000ffc00ffc00) else (if j<11 then 0x30300003fff00000000000030fe0001fffe000000000fe0001fffe000000000f000003fffff00000000000000030fe0001fffe000000000fe0001fffe000000000f000003fffff000000000000000ffff00000003ffffffffffff00000000000ffffffffffffffff00000000000fffffffffff00000fffff else 0xc0c0fffc000000000000000c0fffffe0000000000000fffffe0000000000000ffffffc00000000000000000000c0fffffe0000000000000fffffe0000000000000ffffffc00000000000000000000fffffffffffc0000000ffffffffffffffff00000000000ffffffffffffffff00000000000fffff00000)) else (if j<14 then (if j<13 then 0xff0000000000000000000ff0000000000000000000fffffffffffffffffff000000000000000000000000000ff0000000000000000000fffffffffffffffffff000000000000000000000000000fffffffffffffffffff000000000000000000000000000fffffffffffffffffffffffffff0000000000 else 0xff000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000) else (if j<15 then 0xfffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
def heavy (k : Nat) := (0x0 : Nat).testBit k
def count (k : Bool) : Nat := if k then 960 else 96
def plane (kind sg : Bool) (j : Nat) := if kind then (if sg then six1 j else six0 j) else (if sg then five1 j else five0 j)
def fixed : Nat := 0x10000001010000110000000000000000000000000000000000000000000000000111111010111100
def slot (k j : Nat) : Nat := if k<16 then
    64*(k/4)+16*(j/4)+4*(j%4)+k%4
  else 64*(j/4)+16*((k-16)/4)+4*(k%4)+j%4
private theorem boundedSlot {k j : Nat} (hk : k<32) (hj : j<16) : slot k j<256 := by
  unfold slot; split <;> omega
private def physical (k : Nat) (positive : Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => physical k positive m n |||
    (if m.testBit n then 2^(if positive then slot k n else slot k n+256) else 0)
private def coverage (kind positive : Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => coverage kind positive m n |||
    (if m.testBit n then plane kind positive n else 0)
private theorem localBit {kind positive : Bool} {m i : Nat} (n : Nat)
    (hit : (coverage kind positive m n).testBit i = true) :
    ∃ j<n, m.testBit j=true ∧ (plane kind positive j).testBit i=true := by
  induction n with
  | zero => simp [coverage] at hit
  | succ n ih =>
    simp only [coverage,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h | h
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      exact ⟨j,by omega,h1,h2⟩
    · cases yes : m.testBit n
      · simp [yes] at h
      · exact ⟨n,by omega,yes,by simpa [yes] using h⟩
private theorem physicalBit {k m j : Nat} {sg : Bool} (n : Nat) (hj : j<n) (hm : m.testBit j=true) :
    (physical k sg m n).testBit (if sg then slot k j else slot k j+256)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [physical,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact Or.inl (ih h)
    · exact Or.inr (by cases sg <;> simp [hm])
def fits (P : Nat → Prop) (k : Nat) : Prop :=
  ∃ i < count (heavy k), ∀ j<16, ∀ sg : Bool,
    (plane (heavy k) sg j).testBit i=true →
    (if sg then P (slot k j) else ¬P (slot k j))
private theorem fromLocal {P : Nat → Prop} {k m : Nat} (hk : k<32)
    (dom : fits P k) (sg : Bool)
    (ok : coverage (heavy k) sg m 16=2^(count (heavy k))-1) :
    Holds P (physical k sg m 16) := by
  obtain ⟨i,hi,pattern⟩ := dom
  have hit : (coverage (heavy k) sg m 16).testBit i=true := by
    rw [ok,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  obtain ⟨j,hj,hm,hbit⟩ := localBit 16 hit
  have b := boundedSlot hk hj
  have good := pattern j hj sg hbit
  refine ⟨if sg then slot k j else slot k j+256,by cases sg <;> simp <;> omega,physicalBit 16 hj hm,?_⟩
  cases sg
  · simpa [literal,show ¬slot k j+256<256 by omega] using good
  · simpa [literal,b] using good
private theorem shorten {P : Nat → Prop} {full reduced fixed : Nat}
    (h : Holds P full) (ex : Excluded P fixed)
    (inc : full &&& (reduced ||| fixed)=full) : Holds P reduced := by
  obtain ⟨i,hi,hb,hl⟩ := h
  have b := congrArg (fun n : Nat => n.testBit i) inc
  simp only [Nat.testBit_and,Nat.testBit_or,hb] at b
  have both : reduced.testBit i=true ∨ fixed.testBit i=true := by simpa using b
  rcases both with r | f
  · exact ⟨i,hi,r,hl⟩
  · exact False.elim (ex i hi f hl)

private def sites_0_28 (j : Nat) := (if j<14 then (if j<7 then (if j<3 then (if j<1 then ([0,1,64,65] : List Nat) else (if j<2 then ([0,2,128,130] : List Nat) else ([0,3,192,195] : List Nat))) else (if j<5 then (if j<4 then ([0,4,16,20] : List Nat) else ([0,8,32,40] : List Nat)) else (if j<6 then ([0,12,48,60] : List Nat) else ([0,5,17,20,65,68,80,85] : List Nat)))) else (if j<10 then (if j<8 then ([0,6,18,20,130,132,144,150] : List Nat) else (if j<9 then ([0,7,19,20,195,196,208,215] : List Nat) else ([0,9,33,40,65,72,96,105] : List Nat))) else (if j<12 then (if j<11 then ([0,10,34,40,130,136,160,170] : List Nat) else ([0,11,35,40,195,200,224,235] : List Nat)) else (if j<13 then ([0,13,49,60,65,76,112,125] : List Nat) else ([0,14,50,60,130,140,176,190] : List Nat))))) else (if j<21 then (if j<17 then (if j<15 then ([0,15,51,60,195,204,240,255] : List Nat) else (if j<16 then ([0,1,2,64,66,67,129,130,131,192,193,195] : List Nat) else ([0,1,2,65,66,67,128,129,131,192,194,195] : List Nat))) else (if j<19 then (if j<18 then ([0,1,4,16,17,21,65,68,69,80,84,85] : List Nat) else ([0,1,8,32,33,41,65,72,73,96,104,105] : List Nat)) else (if j<20 then ([0,1,12,48,49,61,65,76,77,112,124,125] : List Nat) else ([0,2,4,16,18,22,130,132,134,144,148,150] : List Nat)))) else (if j<24 then (if j<22 then ([0,2,8,32,34,42,130,136,138,160,168,170] : List Nat) else (if j<23 then ([0,2,12,48,50,62,130,140,142,176,188,190] : List Nat) else ([0,3,4,16,19,23,195,196,199,208,212,215] : List Nat))) else (if j<26 then (if j<25 then ([0,3,8,32,35,43,195,200,203,224,232,235] : List Nat) else ([0,3,12,48,51,63,195,204,207,240,252,255] : List Nat)) else (if j<27 then ([0,4,8,16,24,28,36,40,44,48,52,60] : List Nat) else ([0,4,8,20,24,28,32,36,44,48,56,60] : List Nat))))))
def sites (j : Nat) : List Nat := sites_0_28 j
private def edge (t : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => 2^((x ^^^ t)%256) ||| edge t xs
private theorem ebit {x t : Nat} {xs : List Nat} (h : x ∈ xs) :
    (edge t xs).testBit ((x ^^^ t)%256) = true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [edge,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | inXs
    · exact Or.inl Nat.testBit_two_pow_self
    · exact Or.inr (ih inXs)
def hits (P : Nat → Prop) : Prop := ∀ j<28, ∀ t<256, ∃ x ∈ sites j, P ((x ^^^ t)%256)
private def source (z : Nat) : Nat :=
  if z%2=0 then edge (z/64%256) (sites (z/2%32))
  else physical (z/2%32) (z/64%2 == 1) (z/128) 16
private def soundRule (z : Nat) : Bool :=
  if z%2=0 then decide (z/2%32<28) else
    decide (z/2%32<15) && (coverage (heavy (z/2%32)) (z/64%2 == 1) (z/128) 16 == 2^(count (heavy (z/2%32)))-1)
private theorem sourceH {P : Nat → Prop} (hp : ∀ k<15, fits P k) (hm : hits P)
    (z : Nat) (ok : soundRule z=true) : Holds P (source z) := by
  by_cases even : z%2=0
  · have sh : z/2%32<28 := by simpa [soundRule,even] using ok
    obtain ⟨x,hx,yes⟩ := hm _ sh (z/64%256) (Nat.mod_lt _ (by decide))
    have bound : (x ^^^ (z/64%256))%256<256 := Nat.mod_lt _ (by decide)
    refine ⟨(x ^^^ (z/64%256))%256,by omega,?_,?_⟩
    · simpa [source,even] using (ebit (t:=z/64%256) hx)
    · simpa [literal,bound] using yes
  · have hk : z/2%32<32 := Nat.mod_lt _ (by decide)
    have cert : z/2%32<15 ∧ coverage (heavy (z/2%32)) (z/64%2 == 1) (z/128) 16=2^(count (heavy (z/2%32)))-1 := by simpa [soundRule,even] using ok
    have rule := fromLocal hk (hp _ cert.1) (z/64%2 == 1) (m:=z/128) cert.2
    simpa [source,even] using rule

private def route_0_21 (n : Nat) := (if n<10 then (if n<5 then (if n<2 then (if n<1 then 0x46001b62001b26001d46001d62001d64001964001d38001958001938001b38001d58001d68001d70001970001b70001d else 0x18801b03801d05801d09801d11801d06801d18801d07001919001907001b19001b07001d19001d260019460019620019) else (if n<3 then 0x44401b04c01d10c01d44401d50401d03801905801909801911801906801918801903801b05801b09801b11801b06801b else (if n<4 then 0x3201909201922201928201903201b09201b22201b28201b03201d09201d22201d28201d10c01944401950401910c01b else 0x50101900701b01301b02301b10501b40501b50101b00701d01301d02301d10501d40501d03101d11101d42101d50101d))) else (if n<7 then (if n<6 then 0x681d08281d20281d00c81d04481d04881d08881d24081d28081d007019013019023019105019405019031019111019 else 0x4481904881908881924081928081900381b00581b00681b08281b20281b00c81b08881b24081b28081b00381d00581d) else (if n<8 then 0x9041b44041b48041b00641d01241d08241d04441d40441d05041d09041d44041d48041d003819005819006819082819 else (if n<9 then 0x461d00621d02221d20221d00c21d10421d02821d10821d22021d30021d00641908241940441944041948041905041b else 0x2221920221900c21902821910821922021930021900261b00461b02221b20221b02821b10821b22021b30021b00261d)))) else (if n<15 then (if n<12 then (if n<11 then 0x71d10031d20031d01051d04051d00191d04091d20091d01111d10111d05011d11011d24011d30011d002619004619 else 0x20091901111910111911011924011930011900071b10031b20031b01051b04051b20091b01111b05011b11011b30011b) else (if n<13 then 0x40049d00189d00889d08089d02109d40109d02809d08809d42009d48009d100319200319010519040519001919040919 else (if n<14 then 0x119b00069b00829b02029b08049b40049b00889b48009b00039d00059d00099d00119d00069d00829d02029d08049d else 0x59900099900119900829902029908049940049900889908089902109940109902809908809948009900039b00099b))) else (if n<18 then (if n<16 then 0x640015640017380011580011680011380013580013680013380015580015680015700011700013700015700017000399 else (if n<17 then 0x190015070017190017260011460011620011260013460013620013260015460015620015460017620017640011640013 else 0x58015098015118015068015188015038017058017098017118017068017188017070011190011070013190013070015)) else (if n<19 then 0x50401504c01710c017444017038011058011098011118011068011188011038013058013098013118013068013038015 else (if n<20 then 0x9201522201528201522201728201704c01110c01144401150401104c01310c01344401350401304c01510c015444015 else 0x7017013017023017105017405017421017501017032011092011222011282011032013092013222013282013032015)))))
private def route_21_43 (n : Nat) := (if n<32 then (if n<26 then (if n<23 then (if n<22 then 0x23013105013405013031013111013421013501013007015013015023015105015405015031015111015421015501015 else 0x8281700c817048817088817240817007011013011023011105011405011031011111011421011501011007013013013) else (if n<24 then 0x24081328081300381500581500681508281520281500c815044815048815088815240815280815003817005817006817 else (if n<25 then 0x8281120281100c81104481104881108881124081128081100381300581300681308281300c813044813048813088813 else 0x480413006415012415082415044415404415050415090415440415480415006417044417480417003811005811006811))) else (if n<29 then (if n<27 then 0x108217300217006411012411082411044411404411050411090411440411480411012413082413044413090413440413 else (if n<28 then 0x261500461502221520221500c215104215028215108215220215300215002617004617006217022217202217104217 else 0xc21110421102821110821122021130021100261300461300621302221320221300c213104213108213220213300213)) else (if n<30 then 0x110115300115100317200317010517040517040917101117050117240117300117002611004611006211022211202211 else (if n<31 then 0x40913200913011113101113050113110113240113300113000715100315200315010515040515011115101115050115 else 0x40511001911040911200911011111101111050111110111240111300111000713100313200313010513040513001913)))) else (if n<37 then (if n<34 then (if n<33 then 0x597000997001197008297020297080497400497001897008897088097420097480097000711100311200311010511 else 0x80893021093401093028093088093420093480093000995001195000695020295080495021095088095480095000397) else (if n<35 then 0x21091401091028091088091480091000393000593000993001193000693008293020293080493400493001893008893 else (if n<36 then 0x58000d68000d70000970000b70000d000391000591000991001191000691020291080491400491001891008891080891 else 0x26000d46000d62000d26000f46000f62000f64000964000b64000d38000958000968000938000b58000b68000b38000d))) else (if n<40 then (if n<38 then 0x11800f06800f07000919000907000b19000b07000d19000d07000f19000f26000946000962000926000b46000b62000b else (if n<39 then 0x18800903800b05800b09800b11800b06800b18800b03800d05800d09800d11800d06800d18800d03800f05800f09800f else 0x44400950400904c00b10c00b44400b50400b10c00d44400d10c00f44400f50400f038009058009098009118009068009)) else (if n<41 then 0x50100f03200909200922200928200903200b09200b22200b28200b03200d22200d28200d22200f28200f04c00910c009 else (if n<42 then 0x50100b00700d01300d02300d10500d40500d03100d42100d50100d00700f01300f02300f10500f40500f11100f42100f else 0x1300902300910500940500903100911100942100950100900700b01300b02300b10500b40500b03100b11100b42100b)))))
private def route_0_43 (n : Nat) := (if n<21 then route_0_21 n else route_21_43 n)
private def route_43_64 (n : Nat) := (if n<53 then (if n<48 then (if n<45 then (if n<44 then 0x8280d20280d00c80d04480d08880d24080d28080d00380f00580f00680f08280f20280f04880f08880f24080f007009 else 0x24080928080900380b00580b00680b08280b20280b00c80b04480b04880b08880b24080b28080b00380d00580d00680d) else (if n<46 then 0x44040b48040b48040d00640f04440f05040f48040f00380900580900680908280920280900c809044809048809088809 else (if n<47 then 0x640901240908240904440940440905040909040944040948040900640b01240b08240b04440b40440b05040b09040b else 0x30020b00260d00460d00620d02220d20220d02820d30020d00260f00460f02220f20220f10420f10820f22020f30020f))) else (if n<50 then (if n<49 then 0xc20910420902820910820922020930020900260b00460b00620b02220b20220b00c20b10420b02820b10820b22020b else 0x5010d11010d30010d00070f10030f20030f01050f04050f01110f10110f30010f002609004609006209022209202209) else (if n<51 then 0x190b04090b20090b01110b10110b05010b24010b00070d10030d20030d01050d04050d00190d20090d01110d10110d else (if n<52 then 0x1050904050900190904090920090901110910110905010911010924010930010900070b10030b20030b01050b04050b else 0x42008d48008d00058f00098f00118f00068f00828f02028f08048f40048f00188f02108f48008f000709100309200309)))) else (if n<58 then (if n<55 then (if n<54 then 0x48008b00038d00058d00098d00118d00068d00828d02028d08048d40048d00188d00888d08088d02108d40108d02808d else 0x58b00098b00118b00068b00828b02028b08048b40048b00188b00888b08088b02108b40108b02808b08808b42008b) else (if n<56 then 0x70000370000500098900118900068900828902028908048940048900188908088902108902808908808948008900038b else (if n<57 then 0x460003620003260005460005620005460007620007640003640005380003580003680003380005580005680005580007 else 0x98005118005068005188005038007058007098007118007068007070003190003070005190005070007190007260003))) else (if n<61 then (if n<59 then 0x44400350400304c00510c00544400550400504c00710c007444007038003058003098003118003068003188003058005 else (if n<60 then 0x40500703100711100750100703200309200322200328200303200509200522200528200522200728200704c00310c003 else 0x111003421003501003007005013005023005105005405005031005111005421005501005007007013007023007105007)) else (if n<62 then 0x24080528080500380700580700680708280700c807044807088807240807007003013003023003105003405003031003 else (if n<63 then 0x20280300c80304480304880308880324080328080300380500580500680508280520280500c805044805048805088805 else 0x90403440403480403006405082405044405404405050405090405440405480405480407003803005803006803082803)))))
private def route_64_86 (n : Nat) := (if n<75 then (if n<69 then (if n<66 then (if n<65 then 0x22020530020500260700460702220720220700c207028207220207300207006403012403082403044403404403050403 else 0x20220300c20310420302820310820322020330020300260500460500620502220520220500c205104205028205108205) else (if n<67 then 0x200905011105101105050105110105240105300105100307200307010507040507300107002603004603006203022203 else (if n<68 then 0x1903040903200903011103101103050103110103240103300103000705100305200305010505040505001905040905 else 0x987001187000687008287020287080487400487001887401087088087480087000703100303200303010503040503))) else (if n<72 then (if n<70 then 0x480083000385000585000985001185000685008285080485400485001885008885021085401085088085420085480085 else (if n<71 then 0x583000983001183000683008283020283080483400483001883008883080883021083401083028083088083420083 else 0xb00000a02000a00000902000900000702000700000502000500000402000400000302000300000202000200000383)) else (if n<73 then 0x55001b2b001d33001d4d001d35001d55001d1e00191e001b1e001d000e02000e00000d02000d00000c02000c00000b02 else (if n<74 then 0x2c801d4c801d34801d54801d2b00194b00193300195300192d00194d001935001955001933001b53001b4d001b35001b else 0x2c801934801954801961801b2a801b4a801b32801b52801b2c801b34801b54801b61801d2a801d4a801d32801d52801d)))) else (if n<80 then (if n<77 then (if n<76 then 0x42c01d28c01d48c01d60c01d13401d43401d0d401d15401d49401d16401d1c401d2c401d34401d4a8019328019528019 else 0x2c401934401941c01b22c01b42c01b60c01b13401b43401b15401b16401b32401b1c401b2c401b34401b41c01d22c01d) else (if n<78 then 0x1a201d4a201d52201d4c201d41c01922c01942c01928c01960c0191340194340190d40191540191640193240191c4019 else (if n<79 then 0x6601d42601d0c601d18601d48601d60601d0aa01d12a01d0ca01d24a01d25201d45201d31201d51201d61201d0e201d else 0x1a20195220194c201908e01b48601b0ca01b24a01b25201b31201b4c201b01e01d02e01d08e01d20e01d11601d41601d))) else (if n<83 then (if n<81 then 0x34101d02e01908e01920e0191160191260190c60194860190aa01912a0190ca01924a0192520193120195120190e2019 else (if n<82 then 0x24501d28501d41901d0a901d12901d14901d44901d48901d25101d45101d29101d49101d16101d1a101d2a101d32101d else 0x2a101b32101b34101b04b01d08b01d10b01d24301d44301d18301d48301d01d01d02d01d08d01d09501d06501d22501d)) else (if n<84 then 0x5501b09501b06501b22501b24501b41901b0a901b12901b14901b44901b25101b45101b29101b49101b16101b1a101b else (if n<85 then 0x1490194490192510194510192910194910196110191610191a10192a101932101934101918301b01d01b02d01b08d01b else 0x54081d08b01910b01944301918301901d01902d01908d0190550190950190650192250192450194190190a9019129019)))))
private def route_43_86 (n : Nat) := (if n<64 then route_43_64 n else route_64_86 n)
private def route_0_86 (n : Nat) := (if n<43 then route_0_43 n else route_43_86 n)
private def route_86_107 (n : Nat) := (if n<96 then (if n<91 then (if n<88 then (if n<87 then 0x30481d60481d21881d42881d30881d50881d60881d0b081d23081d0d081d15081d31081d0e081d4a081d1c081d4c081d else 0x48181d60181d01a81d10a81d05281d11281d42281d44281d50281d03481d09481d11481d22481d42481d18481d48481d) else (if n<89 then 0x15081b31081b0e081b1c081b01981d02981d10981d40981d05181d09181d21181d06181d0a181d14181d44181d18181d else (if n<90 then 0x11281b44281b03481b09481b11481b22481b42481b18481b30481b21881b22881b42881b30881b50881b60881b23081b else 0x1c081954081901981b02981b10981b05181b21181b06181b22181b14181b44181b18181b30181b60181b01a81b10a81b))) else (if n<93 then (if n<92 then 0x1848193048196048192188192288194288193088195088196088190b08192308190d08191508193108190e08194a0819 else 0x44181918181930181960181901a81902a81910a819112819062819442819502819034819094819114819224819424819) else (if n<94 then 0x51041d0e041d2a041d1c041d34041d0198190298191098194098190518190918192118190618190a1819221819141819 else (if n<95 then 0x1c41d02c41d08c41d03441d11441d18441d30441d41841d0a841d42841d0c841d14841d50841d23041d43041d31041d else 0x10341d01541d02541d08541d06141d0a141d14141d18141d02a41d04a41d10a41d06241d42241d30241d50241d60241d)))) else (if n<101 then (if n<98 then (if n<97 then 0x1c041b34041b011c1d041c1d081c1d00ac1d042c1d402c1d014c1d084c1d204c1d018c1d408c1d210c1d600c1d04341d else 0x3441b11441b22441b18441b30441b41841b42841b0c841b14841b50841b23041b43041b31041b51041b61041b2a041b) else (if n<99 then 0x18c1b408c1b210c1b600c1b01541b02541b08541b41141b06141b0a141b14141b18141b30241b60241b01c41b02c41b else (if n<100 then 0x4304193104195104190e04192a04191c04192c0419340419011c1b041c1b081c1b401c1b042c1b402c1b014c1b084c1b else 0x50241960241901c41902c4190344191144192244191844193044194184190a84194284190c8419148419508419230419))) else (if n<104 then (if n<102 then 0x204c19018c19408c19210c19600c190154190254194114190614190a141914141918141902a41910a419062419302419 else (if n<103 then 0x15021d25021d29021d16021d1a021d52021d54021d011c19041c19081c19401c1900ac19042c19402c19014c19084c19 else 0x5421d09421d06421d42421d24421d28421d48421d60421d21821d24821d44821d28821d48821d60821d0b021d13021d)) else (if n<105 then 0xb21d01521d02521d20521d01921d40921d21121d12121d60121d04a21d05221d44221d18221d48221d50221d03421d else (if n<106 then 0x28061d50061d60061d009a1d021a1d101a1d201a1d102a1d024a1d084a1d204a1d208a1d060a1d0a0a1d140a1d180a1d else 0x2161d10161d40161d01861d04861d08861d40861d03061d11061d21061d06061d0a061d42061d14061d24061d18061d)))))
private def route_107_129 (n : Nat) := (if n<118 then (if n<112 then (if n<109 then (if n<108 then 0x48821b60821b13021b15021b29021b16021b1a021b4a021b52021b54021b001e1d008e1d040e1d080e1d200e1d01161d else 0x1521b02521b01921b40921b21121b12121b60121b03421b05421b06421b24421b28421b60421b21821b24821b44821b) else (if n<110 then 0x14061b24061b18061b28061b50061b60061b009a1b021a1b101a1b201a1b024a1b204a1b208a1b060a1b140a1b180a1b else (if n<111 then 0x80e1b200e1b01161b02161b10161b40161b01861b04861b08861b40861b03061b11061b21061b06061b0a061b42061b else 0x4482194882196082190b02191302191502192502192902191602191a02194a0219520219540219001e1b008e1b040e1b))) else (if n<115 then (if n<113 then 0x8a219052219442219182219502219034219054219094219064219424219244219284219484219604219218219248219 else (if n<114 then 0x208a19060a190a0a19140a19180a1900b21940321901521902521920521901921940921921121912121960121901a219 else 0x210619060619420619140619240619180619500619600619009a19021a19101a19201a19042a19024a19084a19204a19)) else (if n<116 then 0x54011d001e19008e19040e19080e19200e19011619021619101619401619018619048619088619408619030619110619 else (if n<117 then 0x41411d14411d60411d21811d12811d22811d0c811d14811d23011d43011d49011d61011d16011d52011d1c011d4c011d else 0x6111d22111d44111d28111d48111d60111d01611d04611d10611d20611d06211d12211d0c211d18211d01c11d20c11d)))) else (if n<123 then (if n<120 then (if n<119 then 0x1891d02891d10891d03091d09091d42091d18091d48091d50091d08311d00d11d04511d20511d02911d04911d08911d else 0x10251d20251d00c51d10451d20451d02851d08851d10851d42051d18051d50051d01291d02291d01491d10491d40491d) else (if n<121 then 0x8831d03031d09031d06031d42031d44031d48031d002d1d004d1d008d1d400d1d00551d02151d08151d40151d02251d else (if n<122 then 0x1c011b4c011b004b1d008b1d020b1d080b1d00531d00931d02131d40131d04231d01431d04431d40431d01831d04831d else 0x1611b0c211b18211b01c11b20c11b41411b21811b12811b14811b28811b23011b43011b29011b49011b16011b52011b))) else (if n<126 then (if n<124 then 0x50051b01291b01491b10491b40491b01891b02891b10891b03091b09091b18091b50091b00d11b08911b06111b60111b else (if n<125 then 0x48031b004d1b008d1b400d1b00551b02151b40151b02251b20251b00c51b10451b20451b02851b10851b42051b18051b else 0x20b1b080b1b00531b00931b02131b40131b01231b01431b04431b40431b01831b08831b03031b09031b06031b44031b)) else (if n<127 then 0x1281192281190c81191481192881192301194301192901196101191601195201191c01194c0119540119004b1b008b1b else (if n<128 then 0x491190891190611194411192811196011190161191221190c211918211901c11920c119414119144119604119218119 else 0x1491910491940491901891902891910891903091909091942091918091950091908311900d119045119205119029119)))))
private def route_86_129 (n : Nat) := (if n<107 then route_86_107 n else route_107_129 n)
private def route_129_150 (n : Nat) := (if n<139 then (if n<134 then (if n<131 then (if n<130 then 0x40151902251920251900c519104519204519028519088519108519220519420519180519500519012919022919102919 else 0x48319088319030319090319060319420319440319480319004d19008d19080d19400d19003519005519021519081519) else (if n<132 then 0x32009d2c009d004b19008b19020b19080b19005319009319021319401319042319082319014319044319404319018319 else (if n<133 then 0xc409d18409d41809d24809d44809d30809d50809d60809d0b009d13009d0d009d45009d51009d0e009d1a009d2a009d else 0x9109d24109d18109d28109d30109d00e09d02609d08609d40609d01a09d20a09d41209d60209d40c09d06409d12409d))) else (if n<136 then (if n<135 then 0x5089d11089d06089d30089d50089d60089d00b09d08309d20309d00d09d04509d08509d01909d04909d10909d05109d else 0x2449d10449d01849d04849d10849d03049d11049d06049d22049d24049d30049d02289d40289d02489d10489d40489d) else (if n<137 then 0x50029d60029d002c9d004c9d010c9d040c9d200c9d00349d00549d01149d04149d10149d00a49d02249d20249d00c49d else (if n<138 then 0x1129d10129d20129d01229d08229d40229d04429d08429d40429d05029d09029d11029d24029d44029d18029d28029d else 0x9019d41019d06019d12019d22019d0c019d44019d18019d28019d50019d60019d004a9d040a9d100a9d200a9d00529d)))) else (if n<144 then (if n<141 then (if n<140 then 0x32009b2c009b00619d01219d02219d08219d20219d00c19d04419d10419d40419d01819d04819d10819d20819d03019d else 0x6409b12409b0c409b18409b41809b24809b30809b50809b60809b0b009b13009b45009b51009b0e009b1a009b2a009b) else (if n<142 then 0x30089b50089b60089b08309b00d09b04509b08509b04909b10909b05109b24109b18109b30109b20a09b60209b40c09b else (if n<143 then 0x10849b03049b11049b06049b22049b24049b30049b40289b02489b10489b40489b03089b05089b11089b06089b22089b else 0x60029b002c9b004c9b010c9b040c9b200c9b00549b01149b04149b10149b20249b00c49b02449b10449b01849b04849b))) else (if n<147 then (if n<145 then 0x40a9b100a9b200a9b00529b01129b10129b04429b08429b40429b05029b11029b24029b44029b18029b28029b50029b else (if n<146 then 0x40419b01819b04819b10819b20819b03019b09019b41019b06019b12019b22019b18019b28019b50019b60019b004a9b else 0x5080996080990b00991300990d00994500995100991a00992a00993200992c009901219b02219b00c19b04419b10419b)) else (if n<148 then 0x18109928109930109940609920a09941209960209940c0990640991240990c4099184099418099248099448099308099 else (if n<149 then 0x11089906089922089944089930089950089960089908309900d099045099019099049099109099051099091099241099 else 0x18499048499108499030499110499060499220499240499300499022899402899024899104899404899030899050899)))))
private def route_150_172 (n : Nat) := (if n<161 then (if n<155 then (if n<152 then (if n<151 then 0x280299500299600299002c99004c99010c99040c99200c9900549901149904149910149920249900c499024499104499 else 0x100a99200a99005299011299101299201299402299044299084299404299050299090299110299240299440299180299) else (if n<153 then 0x48199108199208199030199090199410199060199120199220199440199180199280199500199600199004a99040a99 else (if n<154 then 0x5300172d00174d00173500175500171e00111e00131e00151e001701219902219900c199044199104199404199018199 else 0x5300132d00134d00133500135500132b00154b00153300155300152d00154d00153500155500152b00174b0017330017))) else (if n<158 then (if n<156 then 0x5280172c80174c80173480175480172b00114b00113300115300112d00114d00113500115500112b00134b0013330013 else (if n<157 then 0x3280135280133480135480136180154a80153280155280152c80154c80153480155480156180172a80174a8017328017 else 0x1640173240171c40172c40173440176180112a80113280115280112c80114c80113480115480116180132a80134a8013)) else (if n<159 then 0x1640153240151c40152c401534401541c01722c01742c01728c01748c01760c0171340174340170d4017154017494017 else (if n<160 then 0x4940131640131c40132c401334401341c01522c01542c01528c01548c01560c0151340154340150d4015154015494015 else 0x4940111640113240111c40112c401134401141c01322c01342c01328c01348c01360c0131340134340130d4013154013)))) else (if n<166 then (if n<163 then (if n<162 then 0x5120176120170e20171a20174a20175220174c201741c01122c01142c01128c01160c0111340114340110d4011154011 else 0x1260174260170c601718601748601730601760601721a0170aa01712a0170ca01724a01730a017252017452017312017) else (if n<164 then 0x4520153120155120156120150e20151a20155220154c201501e01702e01708e01720e017056017116017416017066017 else (if n<165 then 0x4a20134c201302e01520e0150560151160154160150660151260154260150c601524601521a01512a0150ca015252015 else 0x2460131860134860133060136060130aa01312a0130ca01324a0132520134520133120135120136120130e20131a2013))) else (if n<169 then (if n<167 then 0x6120110e20111a20114a20115220114c201101e01302e01308e01320e0130560131160130660131260134260130c6013 else (if n<168 then 0xc601124601118601148601130601160601121a0110aa01112a0110ca01124a01130a011252011452011312011512011 else 0x4910176110171610171a10172a101732101734101701e01102e01120e011056011116011416011066011126011426011)) else (if n<170 then 0x8d0170550170950170650172250172450172850174190170a9017129017149017449017489017251017451017291017 else (if n<171 then 0x1610151a10152a101532101534101504b01708b01710b01724301744301718301748301730301760301701d01702d017 else 0x950150650152250152450152850154190150a9015129015149015449015489015251015451015291015491015611015)))))
private def route_129_172 (n : Nat) := (if n<150 then route_129_150 n else route_150_172 n)
private def route_86_172 (n : Nat) := (if n<129 then route_86_129 n else route_129_172 n)
private def route_0_172 (n : Nat) := (if n<86 then route_0_86 n else route_86_172 n)
private def route_172_193 (n : Nat) := (if n<182 then (if n<177 then (if n<174 then (if n<173 then 0x1610131a10132a101332101334101304b01508b01510b01524301544301518301530301501d01502d01508d015055015 else 0x950130650132250132450132850134190130a9013129013149013449013489013251013451013291013491013611013) else (if n<175 then 0x1a10112a101132101134101104b01308b01310b01324301318301348301330301360301301d01302d01308d013055013 else (if n<176 then 0x650112250112450112850114190110a9011129011149011449011489011251011451011291011491011611011161011 else 0x4c081754081704b01108b01110b01124301144301118301148301130301160301101d01102d01108d011055011095011))) else (if n<179 then (if n<178 then 0x4848173048176048172188172288174288173088175088176088170b08172308171508173108170e08174a08171c0817 else 0x30181760181701a81702a81710a817112817062817422817442817502817034817094817114817224817424817184817) else (if n<180 then 0x4c08155408150198170298171098174098170518170918172118170618170a1817221817141817441817181817481817 else (if n<181 then 0x3048156048152188152288154288153088155088156088150b08152308150d08151508153108150e08154a08151c0815 else 0x181815481815301815601815052815112815062815442815502815034815094815114815224815424815184815484815)))) else (if n<187 then (if n<184 then (if n<183 then 0x3108130e08134a08131c08135408130298151098154098150518150918152118150618150a1815221815141815441815 else 0x1148132248134248131848133048136048132188132288134288133088135088136088130b08132308130d0813150813) else (if n<185 then 0x618130a181322181314181344181360181301a81302a81310a813112813062813422813442813502813034813094813 else (if n<186 then 0x2308110d08111508113108110e08114a08111c08114c0811540811019813029813109813409813051813091813211813 else 0x5028110348110948111148112248114248111848114848116048112188112288114288113088115088116088110b0811))) else (if n<190 then (if n<188 then 0xa181122181114181144181118181148181130181160181101a81102a81110a811052811112811062811422811442811 else (if n<189 then 0x4304173104175104176104170e04172a04171c04172c0417340417019811029811109811051811091811211811061811 else 0x1c41702c41708c4170344171144172244171844172844173044174184170a84174284170c8417148417508417230417)) else (if n<191 then 0x154170254170854174114170614170a141714141718141702a41704a41710a417062417422417302417502417602417 else (if n<192 then 0x81c17401c1700ac17042c17402c17014c17084c17204c17018c17408c17210c170c0c17600c17043417103417403417 else 0x4284150c84151484155084152304154304153104155104156104150e04152a04151c04152c0415340415011c17041c17)))))
private def route_193_215 (n : Nat) := (if n<204 then (if n<198 then (if n<195 then (if n<194 then 0x10a41506241542241524241530241501c41502c41508c4150344151144152244151844152844153044154184150a8415 else 0x408c15210c150c0c15600c150434151034150154150254150854154114150614150a141514141518141502a41504a415) else (if n<196 then 0x3104135104136104130e04132a04131c04132c0413340413011c15041c15081c15401c1500ac15014c15084c15204c15 else (if n<197 then 0x1c41302c41308c4130344131144132244131844133044134184130a84134284130c8413148413508413230413430413 else 0xc0c13600c130434130154130254134114130614130a141314141318141302a41304a41310a413062413302413602413))) else (if n<201 then (if n<199 then 0x6104110e04112a04111c04112c0411340411011c13041c13401c13042c13402c13014c13204c13018c13408c13210c13 else (if n<200 then 0x344111144112244111844112844113044114184110a84114284110c8411148411508411230411430411310411510411 else 0x854114114110614110a141114141118141102a41110a41106241142241124241130241150241160241101c41102c411)) else (if n<202 then 0xac11042c11402c11014c11084c11204c11018c11408c11210c110c0c11600c11043411103411403411015411025411 else (if n<203 then 0x4882176082170b02171302171502172502172902171602171a02174a0217520217540217011c11041c11081c11401c11 else 0x182217482217502217034217054217094217064217424217244217284217484217604217218217248217448217288217)))) else (if n<209 then (if n<206 then (if n<205 then 0x10321740321701521702521720521701921740921721121712121760121701a21704a21708a217052217112217442217 else 0x9a17021a17101a17201a1700aa17042a17102a17024a17084a17204a17208a17060a170a0a17140a17180a1700b217) else (if n<207 then 0x4016170186170886174086170306171106172106170606170a0617420617140617240617180617280617500617600617 else (if n<208 then 0x1302151502152502152902151602151a02154a0215520215540215001e17008e17040e17200e17011617021617101617 else 0x342150542150942150642154242152442152842154842156042152182152482154482152882154882156082150b0215))) else (if n<212 then (if n<210 then 0xb21510321501521502521520521501921540921521121512121560121504a215052215112215442215182215502215 else (if n<211 then 0x500615600615009a15021a15101a15201a15042a15102a15024a15084a15204a15208a15060a150a0a15140a15180a15 else 0x1016154016150186150486150886154086150306151106152106150606150a0615420615140615240615180615280615)) else (if n<213 then 0x1302131502132502132902131602131a02134a0213520213540213001e15008e15040e15080e15200e15011615021615 else (if n<214 then 0x112213442213182213502213034213054213064213424213244213284213604213248213448213288213488213608213 else 0xa0a13140a13180a1300b21310321301521302521320521301921340921321121312121360121301a21304a213052213)))))
private def route_172_215 (n : Nat) := (if n<193 then route_172_193 n else route_193_215 n)
private def route_215_236 (n : Nat) := (if n<225 then (if n<220 then (if n<217 then (if n<216 then 0x60613420613140613240613500613600613009a13021a13101a13201a1300aa13042a13024a13204a13208a13060a13 else 0x540211001e13008e13040e13080e13200e13011613021613101613401613018613048613088613408613030613210613) else (if n<218 then 0x6042112182112482114482112882114882116082110b02111302111502112502112902111602111a02114a0211520211 else (if n<219 then 0x4a21108a211052211112211442211182211482211502211034211054211094211064211424211244211284211484211 else 0x60a110a0a11140a11180a1100b21110321140321101521102521120521101921140921121121112121160121101a211))) else (if n<222 then (if n<221 then 0x240611180611280611500611600611009a11021a11101a11201a1100aa11042a11102a11024a11084a11204a11208a11 else 0x200e110116110216111016114016110186110486110886114086110306111106112106110606110a0611420611140611) else (if n<223 then 0x1481172881172301174301172901174901176101171601175201171c01174c0117540117001e11008e11040e11080e11 else (if n<224 then 0x461171061172061170621171221170c211718211701c11720c1174141171441176041172181171281172281170c8117 else 0x4311708311720311700d117045117205117029117049117089117061117221117441117281117481117601117016117)))) else (if n<230 then (if n<227 then (if n<226 then 0x600517012917022917102917014917104917404917018917028917108917030917090917420917180917480917500917 else 0x2151708151740151702251720251700c517104517204517028517088517108517220517420517180517280517500517) else (if n<228 then 0x404317018317048317088317030317090317060317420317440317480317004d17008d17080d17400d17003517005517 else (if n<229 then 0x4c0115002b17004b17008b17020b17080b17003317005317009317021317401317012317042317082317014317044317 else 0x18211501c1151441152181151281152281150c81151481152881152301154301152901154901151601155201151c0115))) else (if n<233 then (if n<231 then 0x4311520311500d1150451150291150491150891150611152211152811154811150461152061150621151221150c2115 else (if n<232 then 0x88515108515220515420515180515280515500515600515022915104915028915030915090915420915180915480915 else 0x60315440315480315004d15008d15080d1500351500551502151508151502251510251500c515104515204515028515)) else (if n<234 then 0x1c01134c0113540113020b15080b15005315009315021315401315042315082315014315044315018315030315090315 else (if n<235 then 0x4141131441136041132181131281132281130c8113148113288113230113430113290113490113610113160113520113 else 0x891130611132211134411132811134811136011130161130461131061130621131221130c211318211301c11320c113)))))
private def route_236_258 (n : Nat) := (if n<247 then (if n<241 then (if n<238 then (if n<237 then 0x1891302891310891303091309091342091318091348091350091308311320311300d113045113205113029113049113 else 0x204513028513088513108513220513420513180513280513500513600513012913022913102913014913104913404913) else (if n<239 then 0x480313002d13004d13008d13080d13400d1300351300551302151308151340151302251310251320251300c513104513 else (if n<240 then 0x21313401313012313042313082313014313044313404313018313048313088313030313090313060313420313440313 else 0x4301112901114901116101111601115201111c0111540111002b13004b13008b13020b13080b13003313005313009313))) else (if n<244 then (if n<242 then 0x2121110621111221110c211118211101c11120c1114141111441116041112181111281112281110c8111148111230111 else (if n<243 then 0x20311100d111045111205111029111049111089111061111221111441111281111601111016111046111106111206111 else 0x12911022911102911014911104911404911018911028911030911090911420911180911480911500911043111083111)) else (if n<245 then 0x21511081511401511022511102511104511204511028511088511108511220511420511180511280511500511600511 else (if n<246 then 0x404311048311088311030311090311060311420311440311480311002d11004d11008d11080d11400d11003511005511 else 0x2c0097002b11004b11008b11020b11080b11003311005311009311021311401311012311042311082311014311044311)))) else (if n<252 then (if n<249 then (if n<248 then 0x1840974180972480974480973080975080976080970b00971300970d00974500975100970e00971a00972a0097320097 else 0x18109728109730109700e09702609708609740609701a09720a0974120970a209760209740c0970640971240970c4097) else (if n<250 then 0x44089730089750089760089700b09708309720309700d097045097085097019097049097109097051097091097241097 else (if n<251 then 0x30497110497060497220497240497300497022897402897024897104897404897030897050897110897060897220897 else 0x10c97040c97200c9700349700549701149704149710149700a49720249700c497024497104497018497048497108497))) else (if n<255 then (if n<253 then 0x82297402297044297084297404297050297090297110297240297440297180297280297500297600297002c97004c97 else (if n<254 then 0x440197180197280197500197600197002a97004a97040a97100a97200a97003297005297011297101297201297012297 else 0x20219700c1970441971041974041970181970481971081972081970301970901974101970601971201972201970c0197)) else (if n<256 then 0x4180952480953080950b00951300950d00954500955100951a00952a00953200952c0095006197012197022197082197 else (if n<257 then 0x18109528109530109500e09502609508609540609501a09520a0954120950a20956020950640951240950c4095184095 else 0x44089530089550089560089500b09508309520309500d095045095085095019095049095109095051095091095241095)))))
private def route_215_258 (n : Nat) := (if n<236 then route_215_236 n else route_236_258 n)
private def route_172_258 (n : Nat) := (if n<215 then route_172_215 n else route_215_258 n)
private def route_258_279 (n : Nat) := (if n<268 then (if n<263 then (if n<260 then (if n<259 then 0xc495104495108495030495110495060495220495240495300495012895024895404895030895050895110895060895 else 0x180295280295500295600295002c95004c95010c95040c95200c9500349500549501149510149500a495022495202495) else (if n<261 then 0x280195500195004a95040a95100a95003295011295201295082295044295084295404295050295110295240295440295 else (if n<262 then 0x619501219502219508219520219500c1950441951041950481950301950901954101951201950c0195440195180195 else 0x4180932480934480933080935080936080930b00931300930d00934500935100930e00931a00932a00933200932c0093))) else (if n<265 then (if n<264 then 0x28109330109300e09302609308609340609301a09320a0934120930a209360209340c0930640931240930c4093184093 else 0x30089350089360089300b09308309320309300d093045093085093019093049093109093051093091093241093181093) else (if n<266 then 0x60493220493240493300493012893022893402893024893104893404893030893050893110893060893220893440893 else (if n<267 then 0x349300549301149304149310149300a49302249320249300c493024493104493018493048493108493030493110493 else 0x84293404293050293090293110293240293440293180293280293500293600293002c93004c93010c93040c93200c93)))) else (if n<273 then (if n<270 then (if n<269 then 0x280193500193600193002a93004a93040a93100a93200a93005293011293101293201293012293082293402293044293 else 0x441931041934041930181930481931081932081930301930901934101930601931201932201930c0193440193180193) else (if n<271 then 0xb00911300910d00914500915100910e00911a00912a00913200912c009100619301219302219308219320219300c193 else (if n<272 then 0x2609108609140609101a0914120910a209160209140c0910640911240910c4091184091418091248091308091508091 else 0x60089100b09108309120309100d091045091085091019091049091109091051091091091241091181091281091301091))) else (if n<276 then (if n<274 then 0x60491220491240491300491012891022891024891104891404891030891050891110891060891440891300891500891 else (if n<275 then 0x2c91004c91200c9100549101149104149110149100a491022491202491024491104491018491108491030491110491 else 0x101291201291082291402291044291084291404291050291090291110291240291440291180291280291500291600291)) else (if n<277 then 0x4101910601911201912201910c0191440191180191500191600191004a91040a91100a91200a91003291005291011291 else (if n<278 then 0x4d000f55000f1e00091e000b1e000d1e000f006191012191022191202191044191104191404191108191030191090191 else 0x4d000b35000b55000b2b000d4b000d33000d53000d2d000d4d000d35000d55000d2b000f4b000f33000f53000f2d000f)))))
private def route_279_301 (n : Nat) := (if n<290 then (if n<284 then (if n<281 then (if n<280 then 0x4c800f34800f54800f2b00094b00093300095300092d00094d00093500095500092b000b4b000b33000b53000b2d000b else 0x2c800b34800b61800d2a800d4a800d32800d52800d2c800d4c800d54800d61800f2a800f4a800f32800f52800f2c800f) else (if n<282 then 0x2c400f34400f6180092a80094a80093280095280092c80094c800934800954800961800b2a800b4a800b32800b52800b else (if n<283 then 0x2c400d34400d41c00f22c00f42c00f28c00f48c00f60c00f13400f43400f0d400f15400f49400f16400f32400f1c400f else 0x1c400b2c400b34400b41c00d22c00d42c00d28c00d48c00d60c00d13400d43400d15400d49400d16400d32400d1c400d))) else (if n<287 then (if n<285 then 0x3240091c40092c400934400941c00b22c00b28c00b48c00b60c00b13400b43400b0d400b15400b49400b16400b32400b else (if n<286 then 0x1a200f4a200f52200f4c200f41c00922c00942c00928c00948c00960c0091340094340090d4009154009494009164009 else 0x24600f18600f48600f30600f60600f0aa00f12a00f0ca00f24a00f30a00f25200f45200f31200f51200f61200f0e200f)) else (if n<288 then 0x51200d61200d1a200d4a200d52200d4c200d02e00f08e00f20e00f05600f11600f41600f06600f12600f42600f0c600f else (if n<289 then 0x2e00d08e00d20e00d11600d41600d12600d42600d48600d21a00d0aa00d12a00d0ca00d24a00d25200d45200d31200d else 0x60600b21a00b0aa00b12a00b0ca00b24a00b30a00b25200b45200b31200b51200b61200b1a200b52200b4c200b01e00d)))) else (if n<295 then (if n<292 then (if n<291 then 0x4c200901e00b02e00b08e00b20e00b05600b11600b41600b06600b12600b42600b0c600b24600b18600b48600b30600b else 0x60600921a0090aa00912a0090ca00924a00930a0092520094520093120095120096120090e20091a20094a2009522009) else (if n<293 then 0x34100f01e00902e00908e00920e0090560091160094160090660091260094260090c6009246009186009486009306009 else (if n<294 then 0x28500f41900f0a900f12900f14900f44900f48900f25100f45100f29100f49100f61100f16100f1a100f2a100f32100f else 0x4b00f08b00f10b00f44300f18300f48300f30300f60300f01d00f02d00f08d00f05500f09500f06500f22500f24500f))) else (if n<298 then (if n<296 then 0x41900d0a900d12900d14900d44900d48900d25100d45100d29100d49100d61100d16100d1a100d2a100d32100d34100d else (if n<297 then 0x8b00d10b00d24300d44300d18300d48300d60300d01d00d02d00d08d00d05500d09500d06500d22500d24500d28500d else 0xa900b12900b14900b44900b48900b25100b45100b29100b49100b61100b16100b1a100b2a100b32100b34100b04b00d)) else (if n<299 then 0x34100904b00b10b00b24300b44300b18300b48300b30300b02d00b05500b09500b06500b22500b24500b28500b41900b else (if n<300 then 0x2850094190090a90091290091490094490094890092510094510092910094910096110091610091a10092a1009321009 else 0x4b00908b00924300944300918300948300930300960300901d00902d00908d009055009095009065009225009245009)))))
private def route_258_301 (n : Nat) := (if n<279 then route_258_279 n else route_279_301 n)
private def route_301_322 (n : Nat) := (if n<311 then (if n<306 then (if n<303 then (if n<302 then 0x21880f22880f42880f30880f50880f60880f0b080f23080f0d080f15080f31080f0e080f4a080f1c080f4c080f54080f else 0x2a80f10a80f11280f06280f42280f44280f50280f03480f09480f11480f22480f42480f18480f48480f30480f60480f) else (if n<304 then 0x2980f10980f40980f05180f09180f21180f06180f0a180f22180f14180f44180f18180f48180f30180f60180f01a80f else (if n<305 then 0x21880d22880d42880d30880d50880d60880d0b080d23080d0d080d15080d0e080d4a080d1c080d4c080d54080d01980f else 0x2a80d10a80d05280d11280d06280d42280d44280d50280d03480d09480d11480d22480d42480d18480d30480d60480d))) else (if n<308 then (if n<307 then 0x2980d10980d40980d05180d09180d21180d06180d0a180d22180d14180d44180d18180d48180d30180d60180d01a80d else 0x22880b42880b30880b50880b60880b0b080b23080b0d080b15080b31080b0e080b4a080b1c080b4c080b54080b01980d) else (if n<309 then 0x5280b11280b06280b42280b44280b50280b03480b09480b11480b22480b42480b18480b48480b30480b60480b21880b else (if n<310 then 0x40980b05180b09180b21180b06180b0a180b22180b14180b44180b18180b48180b30180b60180b01a80b02a80b10a80b else 0x3088095088096088090b08092308090d08091508093108090e08094a08091c08094c080954080901980b02980b10980b)))) else (if n<316 then (if n<313 then (if n<312 then 0x62809422809442809502809034809094809114809224809424809184809484809304809604809218809228809428809 else 0x918092118090618090a180922180914180944180918180948180930180960180901a80902a80910a809052809112809) else (if n<314 then 0x50840f23040f43040f31040f51040f61040f0e040f2a040f1c040f2c040f34040f019809029809109809409809051809 else (if n<315 then 0x30240f50240f60240f01c40f02c40f03440f11440f22440f18440f28440f30440f41840f0a840f42840f0c840f14840f else 0x10340f40340f01540f02540f08540f41140f06140f0a140f14140f18140f02a40f04a40f10a40f06240f42240f24240f))) else (if n<319 then (if n<317 then 0x2c040d011c0f041c0f081c0f401c0f00ac0f042c0f402c0f014c0f084c0f204c0f018c0f408c0f210c0f0c0c0f600c0f else (if n<318 then 0x28440d30440d41840d0a840d42840d0c840d14840d50840d23040d43040d31040d51040d61040d0e040d2a040d1c040d else 0x18140d02a40d04a40d10a40d06240d42240d30240d50240d60240d01c40d02c40d08c40d03440d11440d22440d18440d)) else (if n<320 then 0x14c0d084c0d204c0d018c0d408c0d210c0d0c0c0d600c0d40340d01540d02540d08540d41140d06140d0a140d14140d else (if n<321 then 0x43040b31040b51040b61040b0e040b2a040b1c040b2c040b34040b011c0d041c0d081c0d401c0d00ac0d042c0d402c0d else 0x42240b24240b30240b50240b01c40b02c40b08c40b11440b22440b18440b28440b30440b0a840b0c840b14840b23040b)))))
private def route_322_344 (n : Nat) := (if n<333 then (if n<327 then (if n<324 then (if n<323 then 0xc0c0b600c0b04340b10340b01540b02540b08540b41140b06140b0a140b14140b18140b02a40b04a40b10a40b06240b else 0x1c04092c0409340409011c0b041c0b081c0b401c0b00ac0b042c0b402c0b014c0b084c0b204c0b018c0b408c0b210c0b) else (if n<325 then 0x1844092844093044094184090a84094284090c84091484095084092304094304093104095104096104090e04092a0409 else (if n<326 then 0x18140902a40904a40910a40906240942240924240930240950240960240901c40902c40908c409034409114409224409 else 0x204c09018c09408c09210c090c0c09600c090434091034094034090154090254090854094114090614090a1409141409))) else (if n<330 then (if n<328 then 0x25020f29020f16020f1a020f4a020f52020f54020f011c09041c09081c09401c0900ac09042c09402c09014c09084c09 else (if n<329 then 0x9420f06420f42420f24420f28420f48420f60420f21820f24820f44820f28820f48820f60820f0b020f13020f15020f else 0x20520f01920f40920f21120f12120f60120f01a20f04a20f05220f11220f44220f18220f48220f50220f03420f05420f)) else (if n<331 then 0x201a0f00aa0f102a0f024a0f084a0f204a0f208a0f060a0f0a0a0f140a0f180a0f00b20f10320f40320f01520f02520f else (if n<332 then 0x8860f40860f03060f11060f21060f06060f0a060f42060f14060f24060f28060f50060f60060f009a0f021a0f101a0f else 0x29020d1a020d4a020d52020d54020d001e0f008e0f040e0f080e0f200e0f01160f02160f10160f40160f01860f04860f)))) else (if n<338 then (if n<335 then (if n<334 then 0x6420d42420d24420d28420d48420d60420d21820d24820d44820d28820d48820d60820d0b020d13020d15020d25020d else 0x2520d20520d01920d40920d21120d12120d60120d01a20d04a20d44220d18220d48220d50220d03420d05420d09420d) else (if n<336 then 0x9a0d021a0d101a0d201a0d00aa0d102a0d024a0d084a0d204a0d060a0d0a0a0d140a0d180a0d00b20d40320d01520d else (if n<337 then 0x40160d01860d04860d08860d40860d03060d11060d21060d0a060d42060d14060d24060d18060d28060d50060d60060d else 0x15020b25020b29020b16020b1a020b4a020b52020b54020b001e0d008e0d040e0d080e0d200e0d01160d02160d10160d))) else (if n<341 then (if n<339 then 0x3420b05420b09420b06420b42420b24420b28420b48420b21820b24820b44820b28820b48820b60820b0b020b13020b else (if n<340 then 0x1520b02520b20520b01920b40920b21120b12120b60120b01a20b04a20b08a20b11220b44220b18220b48220b50220b else 0x101a0b201a0b00aa0b042a0b102a0b024a0b084a0b204a0b208a0b060a0b0a0a0b140a0b180a0b00b20b10320b40320b)) else (if n<342 then 0x1860b04860b08860b03060b11060b21060b06060b0a060b42060b14060b24060b18060b28060b50060b009a0b021a0b else (if n<343 then 0x2502092902091602091a02094a0209520209540209001e0b008e0b040e0b080e0b200e0b01160b02160b10160b40160b else 0x942090642094242092442092842094842096042092182092482094482092882094882096082090b0209130209150209)))))
private def route_301_344 (n : Nat) := (if n<322 then route_301_322 n else route_322_344 n)
private def route_258_344 (n : Nat) := (if n<301 then route_258_301 n else route_301_344 n)
private def route_172_344 (n : Nat) := (if n<258 then route_172_258 n else route_258_344 n)
private def route_0_344 (n : Nat) := (if n<172 then route_0_172 n else route_172_344 n)
private def route_344_365 (n : Nat) := (if n<354 then (if n<349 then (if n<346 then (if n<345 then 0x1920940920921120912120960120901a20904a20908a209052209112209442209182209482209502209034209054209 else 0x42a09102a09024a09084a09204a09208a09060a090a0a09140a09180a0900b209103209403209015209025209205209) else (if n<347 then 0x1106092106090606090a0609420609140609240609180609280609500609600609009a09021a09101a09201a0900aa09 else (if n<348 then 0x4c010f54010f001e09008e09040e09080e09200e09011609021609101609401609018609048609088609408609030609 else 0x14410f60410f21810f12810f22810f0c810f14810f28810f23010f43010f29010f49010f61010f16010f52010f1c010f))) else (if n<351 then (if n<350 then 0x22110f44110f28110f48110f60110f01610f04610f10610f20610f06210f12210f0c210f18210f01c10f20c10f41410f else 0x2890f10890f03090f42090f18090f50090f04310f08310f20310f00d10f04510f20510f02910f04910f08910f06110f) else (if n<352 then 0x20450f02850f10850f22050f42050f18050f28050f50050f60050f01290f02290f10290f01490f10490f40490f01890f else (if n<353 then 0x48030f002d0f004d0f008d0f080d0f400d0f00350f00550f02150f08150f40150f02250f10250f20250f00c50f10450f else 0x2130f40130f01230f04230f08230f01430f04430f40430f01830f04830f08830f03030f09030f06030f42030f44030f)))) else (if n<359 then (if n<356 then (if n<355 then 0x29010d49010d61010d16010d52010d1c010d4c010d54010d002b0f004b0f008b0f020b0f080b0f00330f00530f00930f else 0x12210d0c210d18210d01c10d20c10d41410d14410d60410d21810d12810d22810d0c810d14810d28810d23010d43010d) else (if n<357 then 0x4510d20510d02910d04910d08910d06110d22110d44110d28110d48110d60110d01610d04610d10610d21210d06210d else (if n<358 then 0x1490d10490d40490d01890d02890d10890d03090d09090d42090d18090d48090d50090d04310d08310d20310d00d10d else 0x20250d00c50d10450d20450d02850d08850d10850d22050d42050d18050d28050d50050d60050d01290d02290d10290d))) else (if n<362 then (if n<360 then 0x9030d06030d42030d44030d48030d002d0d004d0d008d0d080d0d400d0d00350d00550d02150d08150d40150d02250d else (if n<361 then 0x20b0d080b0d00330d00530d00930d02130d40130d04230d08230d01430d04430d40430d01830d04830d08830d03030d else 0x14410b60410b12810b22810b0c810b14810b23010b43010b61010b16010b52010b1c010b4c010b002b0d004b0d008b0d)) else (if n<363 then 0x8910b06110b22110b28110b60110b01610b04610b10610b20610b06210b12210b0c210b18210b01c10b20c10b41410b else (if n<364 then 0x10490b40490b01890b03090b09090b42090b18090b48090b50090b04310b08310b00d10b04510b20510b02910b04910b else 0x40150b02250b10250b00c50b10450b20450b02850b08850b10850b22050b42050b18050b50050b01290b02290b01490b)))))
private def route_365_387 (n : Nat) := (if n<376 then (if n<370 then (if n<367 then (if n<366 then 0x4830b08830b09030b06030b42030b44030b48030b002d0b004d0b008d0b080d0b400d0b00350b00550b02150b08150b else 0x540109008b0b020b0b080b0b00330b00530b00930b02130b40130b01230b04230b08230b01430b04430b40430b01830b) else (if n<368 then 0x6041092181091281092281090c81091481092881092301094301092901094901096101091601095201091c01094c0109 else (if n<369 then 0x2811094811096011090161090461091061092061092121090621091221090c210918210901c10920c109414109144109 else 0x42090918090948090950090904310908310920310900d109045109205109029109049109089109061109221109441109))) else (if n<373 then (if n<371 then 0x420509180509280509500509600509012909022909102909014909104909404909018909028909108909030909090909 else (if n<372 then 0x400d0900350900550902150908150940150902250910250920250900c509104509204509028509088509108509220509 else 0x14309044309404309018309048309088309030309090309060309420309440309480309002d09004d09008d09080d09)) else (if n<374 then 0x1a008f2a008f32008f2c008f004b09008b09020b09080b09003309005309009309021309401309012309042309082309 else (if n<375 then 0x6408f12408f0c408f18408f41808f24808f44808f30808f50808f60808f0b008f13008f0d008f45008f51008f0e008f else 0x10908f05108f24108f18108f28108f30108f00e08f02608f08608f40608f01a08f20a08f41208f0a208f60208f40c08f)))) else (if n<381 then (if n<378 then (if n<377 then 0x5088f11088f06088f22088f44088f30088f50088f60088f00b08f08308f20308f00d08f04508f08508f01908f04908f else 0x1848f04848f10848f03048f11048f06048f22048f24048f30048f01288f02288f40288f02488f10488f40488f03088f) else (if n<379 then 0x60028f002c8f004c8f010c8f040c8f200c8f00348f00548f01148f04148f10148f02248f20248f00c48f02448f10448f else (if n<380 then 0x10128f20128f01228f08228f40228f04428f08428f40428f05028f09028f11028f24028f44028f18028f28028f50028f else 0x6018f12018f22018f0c018f44018f28018f50018f60018f002a8f004a8f040a8f100a8f200a8f00328f00528f01128f))) else (if n<384 then (if n<382 then 0x2c008d00618f01218f02218f20218f00c18f04418f10418f40418f01818f04818f10818f20818f03018f09018f41018f else (if n<383 then 0xc408d18408d41808d24808d44808d30808d50808d60808d0b008d13008d0d008d45008d51008d0e008d1a008d2a008d else 0x10908d05108d09108d24108d18108d28108d30108d00e08d40608d01a08d20a08d41208d60208d40c08d06408d12408d)) else (if n<385 then 0x5088d11088d06088d22088d44088d30088d50088d60088d00b08d08308d20308d00d08d04508d08508d01908d04908d else (if n<386 then 0x1848d04848d10848d03048d11048d06048d22048d24048d30048d01288d02288d40288d02488d10488d40488d03088d else 0x60028d002c8d004c8d010c8d040c8d200c8d00348d00548d01148d04148d10148d00a48d20248d00c48d02448d10448d)))))
private def route_344_387 (n : Nat) := (if n<365 then route_344_365 n else route_365_387 n)
private def route_387_408 (n : Nat) := (if n<397 then (if n<392 then (if n<389 then (if n<388 then 0x10128d20128d01228d08228d40228d04428d08428d40428d05028d09028d11028d24028d44028d18028d28028d50028d else 0x6018d12018d22018d0c018d44018d28018d50018d60018d002a8d004a8d040a8d100a8d200a8d00328d00528d01128d) else (if n<390 then 0x618d01218d02218d08218d20218d00c18d04418d10418d40418d01818d04818d10818d20818d03018d09018d41018d else (if n<391 then 0x6408b12408b0c408b18408b24808b44808b50808b0b008b13008b0d008b45008b0e008b1a008b2a008b32008b2c008b else 0xd08b04508b08508b01908b04908b10908b05108b09108b24108b18108b28108b30108b02608b08608b0a208b40c08b))) else (if n<394 then (if n<393 then 0x22048b24048b30048b02288b02488b10488b03088b05088b11088b06088b22088b44088b30088b50088b60088b08308b else 0x60028b002c8b010c8b040c8b200c8b00548b01148b04148b10148b02448b10448b01848b04848b03048b11048b06048b) else (if n<395 then 0x100a8b200a8b00328b00528b01128b10128b20128b04428b40428b05028b09028b11028b24028b44028b18028b28028b else (if n<396 then 0x3080895080896080890b00891300890d00894500895100890e00891a00892a00893200892c008912018b004a8b040a8b else 0x2608908608940608901a08920a0894120890a208960208940c0890640891240890c4089184089418089248089448089)))) else (if n<402 then (if n<399 then (if n<398 then 0xb08908308920308900d08904508908508901908904908910908905108909108924108918108928108930108900e089 else 0x240489300489012889022889402889024889104889404889030889050889110889060889220889440889300889500889) else (if n<400 then 0x1148904148910148900a48902248920248900c489024489104489018489048489108489030489110489060489220489 else (if n<401 then 0x404289050289090289110289240289440289180289280289500289600289002c89004c89010c89040c89200c89005489 else 0x180189280189600189004a89040a89100a89200a89003289005289011289101289201289012289082289044289084289))) else (if n<405 then (if n<403 then 0xc1890441891041894041890181890481891081892081890301890901894101890601891201892201890c0189440189 else (if n<404 then 0x3500055500052b00074b00073300075300072d00074d00073500075500071e00031e00051e0007012189022189082189 else 0x3480075480072b00034b00033300035300032d00034d00033500035500032b00054b00053300055300052d00054d0005)) else (if n<406 then 0x3480035480036180054a80053280055280052c80054c80053480056180072a80074a80073280075280072c80074c8007 else (if n<407 then 0x4340070d40071540074940071640073240071c40072c40073440076180032a80034a80033280035280032c80034c8003 else 0x4340050d40051540054940051640053240051c40052c400534400541c00722c00742c00728c00748c00760c007134007)))))
private def route_408_430 (n : Nat) := (if n<419 then (if n<413 then (if n<410 then (if n<409 then 0x4340030d40031540034940031640033240031c40032c400334400341c00522c00542c00528c00548c00560c005134005 else 0x4520073120075120076120070e20071a20074a20075220074c200741c00322c00342c00328c00348c00360c003134003) else (if n<411 then 0x660071260074260070c600724600718600748600730600760600721a0070aa00712a0070ca00724a00730a007252007 else (if n<412 then 0x4520053120055120056120050e20051a20054a20055220054c200501e00702e00708e00720e007056007116007416007 else 0x660051260054260050c600524600518600548600530600560600521a0050aa00512a0050ca00524a00530a005252005))) else (if n<416 then (if n<414 then 0x4520033120035120036120030e20031a20034a20035220034c200301e00502e00508e00520e005056005116005416005 else (if n<415 then 0x660031260034260030c600324600318600348600330600360600321a0030aa00312a0030ca00324a00330a003252003 else 0x4510072910074910076110071610071a10072a100732100734100701e00302e00308e00320e003056003116003416003)) else (if n<417 then 0x1d00702d00708d0070550070950070650072250072450072850074190070a9007129007149007449007489007251007 else (if n<418 then 0x4910056110051610051a10052a100532100534100504b00708b00710b007243007443007183007483007303007603007 else 0x8d0050550050950050650052250052450052850054190050a9005129005149005449005489005251005451005291005)))) else (if n<424 then (if n<421 then (if n<420 then 0x1610031a10032a100332100334100304b00508b00510b00524300544300518300548300530300560300501d00502d005 else 0x950030650032250032450032850034190030a9003129003149003449003489003251003451003291003491003611003) else (if n<422 then 0x1c08074c080754080704b00308b00310b00324300344300318300348300330300360300301d00302d00308d003055003 else (if n<423 then 0x4848073048076048072188072288074288073088075088076088070b08072308070d08071508073108070e08074a0807 else 0x60180701a80702a80710a807052807112807062807422807442807502807034807094807114807224807424807184807))) else (if n<427 then (if n<425 then 0x5408050198070298071098074098070518070918072118070618070a1807221807141807441807181807481807301807 else (if n<426 then 0x6048052188052288054288053088055088056088050b08052308050d08051508053108050e08054a08051c08054c0805 else 0x2a80510a805052805112805062805422805442805502805034805094805114805224805424805184805484805304805)) else (if n<428 then 0x298051098054098050518050918052118050618050a180522180514180544180518180548180530180560180501a805 else (if n<429 then 0x2288034288033088035088036088030b08032308030d08031508033108030e08034a08031c08034c0803540803019805 else 0x52803112803062803422803442803502803034803094803114803224803424803184803484803304803604803218803)))))
private def route_387_430 (n : Nat) := (if n<408 then route_387_408 n else route_408_430 n)
private def route_344_430 (n : Nat) := (if n<387 then route_344_387 n else route_387_430 n)
private def route_430_451 (n : Nat) := (if n<440 then (if n<435 then (if n<432 then (if n<431 then 0x4098030518030918032118030618030a180322180314180344180318180348180330180360180301a80302a80310a803 else 0xc84071484075084072304074304073104075104076104070e04072a04071c04072c0407340407019803029803109803) else (if n<433 then 0x24240730240750240760240701c40702c40708c4070344071144072244071844072844073044074184070a8407428407 else (if n<434 then 0x434071034074034070154070254070854074114070614070a140714140718140702a40704a40710a407062407422407 else 0x340405011c07041c07081c07401c0700ac07042c07402c07014c07084c07204c07018c07408c07210c070c0c07600c07))) else (if n<437 then (if n<436 then 0x3044054184050a84054284050c84051484055084052304054304053104055104056104050e04052a04051c04052c0405 else 0x4a40510a40506240542240524240530240550240560240501c40502c40508c405034405114405224405184405284405) else (if n<438 then 0x408c05210c050c0c05600c050434051034054034050154050254050854054114050614050a140514140518140502a405 else (if n<439 then 0x6104030e04032a04031c04032c0403340403011c05041c05081c0500ac05042c05402c05014c05084c05204c05018c05 else 0x344031144032244031844032844033044034184030a84034284030c8403148403508403230403430403310403510403)))) else (if n<445 then (if n<442 then (if n<441 then 0x614030a140314140318140302a40304a40310a40306240342240324240330240350240360240301c40302c40308c403 else 0x402c03014c03084c03204c03018c03408c03210c030c0c03600c03043403103403403403015403025403085403411403) else (if n<443 then 0xb02071302071502072502072902071602071a02074a0207520207540207011c03041c03081c03401c0300ac03042c03 else (if n<444 then 0x502207034207054207094207064207424207244207284207484207604207218207248207448207288207488207608207 else 0x1520702520720520701920740920721120712120760120701a20704a20708a207052207112207442207182207482207))) else (if n<448 then (if n<446 then 0x2902051602051a02054a0205520205540205008e07040e07011607021607021a0700aa07084a07204a07103207403207 else (if n<447 then 0x642054242052442052842054842056042052182052482054482052882054882056082050b0205130205150205250205 else 0x40920521120512120560120501a20504a20508a205052205112205442205182205482205502205034205054205094205)) else (if n<449 then 0x102a05024a05084a05204a05208a05060a050a0a05140a05180a0500b205103205403205015205025205205205019205 else (if n<450 then 0x2106050606050a0605420605140605240605180605280605500605600605009a05021a05101a05201a0500aa05042a05 else 0x540203001e05008e05040e05080e05200e05011605021605101605401605018605048605088605408605030605110605)))))
private def route_451_473 (n : Nat) := (if n<462 then (if n<456 then (if n<453 then (if n<452 then 0x6042032182032482034482032882034882036082030b02031302031502032502032902031602031a02034a0203520203 else 0x4a20308a203052203112203442203182203482203502203034203054203094203064203424203244203284203484203) else (if n<454 then 0x208a03060a030a0a03140a03180a0300b203103203403203015203025203205203019203409203211203121203601203 else (if n<455 then 0xa0603420603140603240603180603280603500603009a03021a03101a03201a03042a03102a03024a03084a03204a03 else 0x1e03008e03040e03080e03200e03011603021603101603401603048603088603408603030603110603210603060603))) else (if n<459 then (if n<457 then 0x451070611076011070161070461070c2107182107414107148107288107230107430107290107610107520107540107 else (if n<458 then 0x48307088307090307440307480307008d0702150702250700c507012907104907404907018907028907180907203107 else 0x1481052881052301054301052901054901056101051601055201051c01054c0105540105080b07401307044307404307)) else (if n<460 then 0x1061052061052121050621051221050c210518210501c10520c1054141051441056041052181051281052281050c8105 else (if n<461 then 0x50090504310508310520310500d105045105205105049105089105061105221105281105481105601105016105046105 else 0x280505500505600505012905022905102905014905104905018905028905108905030905090905420905180905480905)))) else (if n<467 then (if n<464 then (if n<463 then 0x350500550502150508150502250510250520250500c505104505204505028505088505108505220505420505180505 else 0x14305044305404305048305088305030305090305060305420305440305480305002d05004d05008d05080d05400d05) else (if n<465 then 0x1c01034c0103540103002b05004b05008b05020b05080b05003305005305009305021305401305012305042305082305 else (if n<466 then 0x4141031441036041032181031281032281030c8103148103288103230103430103290103490103610103160103520103 else 0x2211034411032811034811036011030161030461031061032061032121030621031221030c210318210301c10320c103))) else (if n<470 then (if n<468 then 0x3090309090342090318090348090350090304310308310320310300d103045103205103029103049103089103061103 else (if n<469 then 0x108503220503420503180503280503500503600503012903022903102903014903104903404903018903028903108903 else 0x4d03008d03080d03400d0300350300550302150308150302250310250320250300c503104503204503028503088503)) else (if n<471 then 0x21303401303012303082303014303044303404303048303088303030303090303060303420303440303480303002d03 else (if n<472 then 0xc40874480875080870b00875100871a00872a00872c0087002b03004b03008b03020b03080b03003303005303009303 else 0x10848711048706048722048724048702288740488706088760088708308700d08701908718108700e087412087602087)))))
private def route_430_473 (n : Nat) := (if n<451 then route_430_451 n else route_451_473 n)
private def route_473_494 (n : Nat) := (if n<483 then (if n<478 then (if n<475 then (if n<474 then 0x2218700c187044187104187410187060187040a87011287044287084287050287180287200c87101487202487104487 else 0x4180852480853080855080856080850b00851300854500855100850e00851a00852a00853200852c0085006187012187) else (if n<476 then 0x24108518108528108530108500e08540608501a08520a0854120850a208560208540c0850640851240850c4085184085 else (if n<477 then 0x11088506088522088530088550088560088500b08508308520308500d085045085085085049085109085051085091085 else 0x104485018485048485108485030485110485060485220485240485300485022885402885024885104885404885030885))) else (if n<480 then (if n<479 then 0x280285500285600285002c85010c85040c85200c8500548501148504148510148500a48502248520248500c485024485 else 0x3285005285011285101285201285012285082285402285044285404285050285090285110285240285440285180285) else (if n<481 then 0x44185104185048185030185090185120185440185180185280185500185600185002a85004a85040a85100a85200a85 else (if n<482 then 0x6080830b00831300830d00834500835100831a00832a00833200832c008300618501218502218508218520218500c185 else 0x8608340608301a08320a0834120830a208360208340c0830640831240830c4083184083418083248083308083508083)))) else (if n<488 then (if n<485 then (if n<484 then 0x8308320308300d08304508308508301908304908310908305108309108324108318108328108330108300e083026083 else 0x30048301288302288340288302488310488340488303088305088311088306088344088330088350088360088300b083) else (if n<486 then 0x4148310148300a48302248320248300c483024483104483018483048483108483030483110483060483220483240483 else (if n<487 then 0x404283050283090283110283240283180283280283500283600283002c83004c83010c83040c83200c83005483011483 else 0x500183600183004a83040a83100a83200a83003283005283011283101283201283012283082283402283044283084283))) else (if n<491 then (if n<489 then 0x441831041834041830181830481831081832081830301830901834101830601831201832201830c0183180183280183 else (if n<490 then 0x7c50000804210c30888c34804c30282c30019c30007c300004200004400618301218302218308218320218300c183 else 0x2409430505433003430001420001444210c70888c74804c70282c70019c70007c74210c50888c54804c50282c50019c5)) else (if n<492 then 0x28010c243222243006643000242000244111147240947050547300347111145240945050545300345000180111143 else (if n<493 then 0x44444444709244744444509244500038044444309244300034200034410c24722224700664710c245222245006645 else 0x58050504303304300054200054404c84728284700784704c84528284500784500048004c843282843007843000442)))))
private def route_494_516 (n : Nat) := (if n<505 then (if n<499 then (if n<496 then (if n<495 then 0x78045000880198043078043000842000844000780000742000744000680000642000644505047033047505045033045 else 0xc44000b80000b42000b44660047660045000a80660043000a42000a44000980000942000944198047078047198045) else (if n<497 then 0x1004001002000f80000f42000f44000e80000e42000e44000d80000d42000d44780047780045000c80780043000c42 else (if n<498 then 0x282cd0019cd0007cd4210cb0888cb4804cb0282cb0019cb0007cb0010444210c90888c94804c90282c90019c90007c9 else 0x11441111492409490505493003490011040011024210cf0888cf4804cf0282cf0019cf0007cf4210cd0888cd4804cd))) else (if n<502 then (if n<500 then 0x22224900664900120400120211114f24094f05054f30034f11114d24094d05054d30034d11114b24094b05054b30034b else (if n<501 then 0x134444444909244900130400130210c24f22224f00664f10c24d22224d00664d10c24b22224b00664b00124410c249 else 0x784d04c84b28284b00784b00144404c84928284900784900140400140244444f09244f44444d09244d44444b09244b)) else (if n<503 then 0x50504f03304f50504d03304d50504b03304b00154450504903304900150400150204c84f28284f00784f04c84d28284d else (if n<504 then 0x7804f19804d07804d19804b07804b001844198049078049001804001802001744001704001702001644001604001602 else 0x1c04001c02001b44001b04001b0266004f66004d66004b001a44660049001a04001a0200194400190400190219804f)))) else (if n<510 then (if n<507 then (if n<506 then 0x7d1002000001f44001f04001f02001e44001e04001e02001d44001d04001d0278004f78004d78004b001c44780049 else 0x888d54804d50282d50019d50007d54210d30888d34804d30282d30019d30007d34210d10888d14804d10282d10019d1) else (if n<508 then 0x1111532409530505533003531111512409510505513003510021004210d70888d74804d70282d70019d70007d74210d5 else (if n<509 then 0x665510c25322225300665310c251222251006651002200111157240957050557300357111155240955050555300355 else 0x785100240044445709245744445509245544445309245344445109245100230010c25722225700665710c255222255))) else (if n<513 then (if n<511 then 0x50505303305350505103305100250004c85728285700785704c85528285500785504c85328285300785304c851282851 else (if n<512 then 0x2900198057078057198055078055198053078053198051078051002800002700002600505057033057505055033055 else 0x19d90007d9002f00002e00002d00780057780055780053780051002c00002b00660057660055660053660051002a00)) else (if n<514 then 0x4210dd0888dd4804dd0282dd0019dd0007dd4210db0888db4804db0282db0019db0007db4210d90888d94804d90282d9 else (if n<515 then 0x665b10c25922225900665911115d24095d05055d30035d11115b24095b05055b30035b111159240959050559300359 else 0x28285b00785b04c85928285900785944445d09245d44445b09245b44445909245910c25d22225d00665d10c25b22225b)))))
private def route_473_516 (n : Nat) := (if n<494 then route_473_494 n else route_494_516 n)
private def route_430_516 (n : Nat) := (if n<473 then route_430_473 n else route_473_516 n)
private def route_344_516 (n : Nat) := (if n<430 then route_344_430 n else route_430_516 n)
private def route_516_537 (n : Nat) := (if n<526 then (if n<521 then (if n<518 then (if n<517 then 0x19805d07805d19805b07805b19805907805950505d03305d50505b03305b50505903305904c85d28285d00785d04c85b else 0x4015c30115c3080dc3040dc32203c31083c31013c30213c3200bc3008bc378005d78005b78005966005d66005b660059) else (if n<519 then 0x6202c31882c30232c300cac34206c30886c34046c300c6c30826c30226c35011c30311c32809c30489c34405c30905c3 else (if n<520 then 0x4a80c34680c30b80c35810c30390c36808c30688c34818c30298c34058c300d8c30238c34604c30984c34054c3082cc3 else 0x2809c50489c54405c50905c54015c50115c5080dc5040dc52203c51083c51013c50213c5200bc5008bc56a00c35880c3))) else (if n<523 then (if n<522 then 0x4604c50984c54054c5082cc56202c51882c50232c500cac54206c50886c54046c500c6c50826c50226c55011c50311c5 else 0x200bc7008bc76a00c55880c54a80c54680c50b80c55810c50390c56808c50688c54818c50298c54058c500d8c50838c5) else (if n<524 then 0x826c70226c75011c70311c72809c70489c74405c70905c74015c70115c7080dc7040dc72203c71083c71013c70213c7 else (if n<525 then 0x4058c700d8c70838c70238c74604c70984c74054c7082cc76202c71882c70232c700cac74206c70886c74046c700c6c7 else 0x1107431047430447432027430127436a00c75880c74a80c74680c70b80c75810c70390c76808c70688c74818c70298c7)))) else (if n<531 then (if n<528 then (if n<527 then 0x58943301943051943105943045943203943013943640543190543013543044d43260343118343105343202b43240743 else 0x105345202b45240745110745104745044745202745012745740143390143350143270143158143701143071143380943) else (if n<529 then 0x701145071145380945058945301945051945105945045945203945013945640545190545013545044d45260345118345 else (if n<530 then 0x44d47260347118347105347202b47240747110747104747044747202747012747740145390145350145270145158145 else 0x350147270147158147701147071147380947058947301947051947105947045947203947013947640547190547013547))) else (if n<534 then (if n<532 then 0x70424306c24338224303a24330624302e243107243027243206a4300ea4350464304c643282643032643740147390147 else (if n<533 then 0x3a24530624502e245107245027245206a4500ea4550464504c645282645032645720243388243328243268243138243 else 0x107247027247206a4700ea4750464704c64728264703264772024538824532824526824513824570424506c245382245)) else (if n<535 then 0x56443407443017443086c43046c4372024738824732824726824713824770424706c24738224703a24730624702e247 else (if n<536 then 0x486445056445407445017445086c45046c456c04435904434d04434704430d844358444305c443682443072443486443 else 0x72447486447056447407447017447086c47046c476c04455904454d04454704450d844558444505c445682445072445)))))
private def route_537_559 (n : Nat) := (if n<548 then (if n<542 then (if n<539 then (if n<538 then 0x26284309a84324684308e84344584310d8432238430938436c04475904474d04474704470d844758444705c447682447 else 0x18c84526284509a84524684508e84544584510d8452238450938456c08433888432c88432688430d884364484318c843) else (if n<540 then 0x64484718c84726284709a84724684708e84744584710d8472238470938476c08453888452c88452688450d8845644845 else (if n<541 then 0x72104359104353104347104313904346504311d0436230431930434270431170436c08473888472c88472688470d8847 else 0x11d04762304719304742704711704772104559104553104547104513904546504511d045623045193045427045117045))) else (if n<545 then (if n<543 then 0x6a20453920452b20452720450ba0456a20433920432b20432720430ba043721047591047531047471047139047465047 else (if n<544 then 0x15c04774404558c04554c04546c04515c04574404358c04354c04346c04315c0436a20473920472b20472720470ba047 else 0x4405c90905c94015c90115c9080dc9040dc92203c91083c91013c90213c9200bc9008bc974404758c04754c04746c047)) else (if n<546 then 0x4054c9082cc96202c91882c90232c900cac94206c90886c94046c900c6c90826c90226c95011c90311c92809c90489c9 else (if n<547 then 0x5880c94a80c94680c90b80c95810c90390c96808c90688c94818c90298c94058c900d8c90838c90238c94604c90984c9 else 0x5011cb2809cb0489cb4405cb0905cb4015cb0115cb080dcb040dcb2203cb1083cb1013cb0213cb200bcb008bcb6a00c9)))) else (if n<553 then (if n<550 then (if n<549 then 0x838cb0238cb4604cb0984cb4054cb082ccb6202cb1882cb0232cb00cacb4206cb0886cb4046cb00c6cb0826cb0226cb else 0x213cd200bcd008bcd6a00cb5880cb4a80cb4680cb0b80cb5810cb0390cb6808cb0688cb4818cb0298cb4058cb00d8cb) else (if n<551 then 0xc6cd0826cd0226cd5011cd0311cd2809cd0489cd4405cd0905cd4015cd0115cd080dcd040dcd2203cd1083cd1013cd else (if n<552 then 0x298cd4058cd00d8cd0838cd0238cd4604cd0984cd4054cd082ccd6202cd1882cd0232cd00cacd4206cd0886cd4046cd else 0x2203cf1083cf1013cf0213cf200bcf008bcf6a00cd5880cd4a80cd4680cd0b80cd5810cd0390cd6808cd0688cd4818cd))) else (if n<556 then (if n<554 then 0x4206cf0886cf4046cf00c6cf0826cf0226cf5011cf0311cf2809cf0489cf4405cf0905cf4015cf0115cf080dcf040dcf else (if n<555 then 0x6808cf0688cf4818cf0298cf4058cf00d8cf0838cf0238cf4604cf0984cf4054cf082ccf6202cf1882cf0232cf00cacf else 0x118349105349202b492407491107491047490447492027490127496a00cf5880cf4a80cf4680cf0b80cf5810cf0390cf)) else (if n<557 then 0x158149701149071149380949058949301949051949105949045949203949013949640549190549013549044d49260349 else (if n<558 then 0x35014b27014b15814b30194b10594b04594b20394b19054b26034b11834b10534b01274b740149390149350149270149 else 0x64054d19054d01354d044d4d26034d11834d10534d202b4d24074d11074d10474d04474d20274d01274d74014b39014b)))))
private def route_516_559 (n : Nat) := (if n<537 then route_516_537 n else route_537_559 n)
private def route_559_580 (n : Nat) := (if n<569 then (if n<564 then (if n<561 then (if n<560 then 0x1274f74014d39014d35014d27014d15814d70114d07114d38094d05894d30194d05194d10594d04594d20394d01394d else 0x10594f04594f20394f01394f64054f19054f01354f044d4f26034f11834f10534f202b4f24074f11074f04474f20274f) else (if n<562 then 0xea4950464904c64928264903264974014f39014f35014f27014f15814f70114f07114f38094f05894f30194f05194f else (if n<563 then 0x4c64b03264b72024938824932824926824913824970424906c24938224903a24930624902e249107249027249206a49 else 0x50464d04c64d28264d03264d72024b38824b32824b26824b70424b38224b03a24b30624b10724b02724b206a4b50464b))) else (if n<566 then (if n<565 then 0x3264f72024d38824d32824d26824d13824d70424d06c24d38224d03a24d30624d02e24d10724d02724d206a4d00ea4d else 0x32824f26824f13824f70424f06c24f38224f03a24f30624f02e24f10724f02724f206a4f00ea4f50464f04c64f28264f) else (if n<567 then 0x5904494d04494704490d844958444905c449682449072449486449056449407449017449086c49046c4972024f38824f else (if n<568 then 0x68244d07244d48644d05644d40744d01744d086c4d046c4d59044b05c44b07244b05644b01744b086c4b046c4b6c0449 else 0x5c44f68244f07244f48644f05644f40744f01744f086c4f046c4f6c044d59044d4d044d47044d0d844d58444d05c44d)))) else (if n<574 then (if n<571 then (if n<570 then 0x64484918c84926284909a84924684908e84944584910d8492238490938496c044f59044f4d044f47044f0d844f58444f else 0x2c884b0d884b64484b18c84b26284b24684b08e84b44584b10d84b22384b09384b6c08493888492c88492688490d8849) else (if n<572 then 0x6c084d38884d2c884d26884d0d884d64484d18c84d26284d09a84d24684d08e84d44584d10d84d22384d09384d6c084b else (if n<573 then 0x1170496c084f38884f2c884f26884f0d884f64484f18c84f26284f09a84f24684f08e84f44584f10d84f22384f09384f else 0x47104b46504b62304b19304b42704b11704b72104959104953104947104913904946504911d049623049193049427049))) else (if n<577 then (if n<575 then 0x19304f42704f11704f72104d59104d53104d47104d13904d46504d11d04d62304d19304d42704d11704d72104b59104b else (if n<576 then 0x39204b2b204b27204b6a20493920492b20492720490ba04972104f59104f53104f47104f13904f46504f11d04f62304f else 0x74404958c04954c04946c04915c0496a204f39204f2b204f27204f0ba04f6a204d39204d2b204d27204d0ba04d6a204b)) else (if n<578 then 0x213d1200bd1008bd174404f58c04f54c04f46c04f15c04f74404d58c04d54c04d46c04d15c04d74404b54c04b15c04b else (if n<579 then 0xc6d10826d10226d15011d10311d12809d10489d14405d10905d14015d10115d1080dd1040dd12203d11083d11013d1 else 0x298d14058d100d8d10838d10238d14604d10984d14054d1082cd16202d11882d10232d100cad14206d10886d14046d1)))))
private def route_580_602 (n : Nat) := (if n<591 then (if n<585 then (if n<582 then (if n<581 then 0x2203d31083d31013d30213d3200bd3008bd36a00d15880d14a80d14680d10b80d15810d10390d16808d10688d14818d1 else 0x4206d30886d34046d300c6d30826d30226d35011d30311d32809d30489d34405d30905d34015d30115d3080dd3040dd3) else (if n<583 then 0x6808d30688d34818d30298d34058d300d8d30838d30238d34604d30984d34054d3082cd36202d31882d30232d300cad3 else (if n<584 then 0x115d5080dd5040dd52203d51083d51013d50213d5200bd5008bd56a00d35880d34a80d34680d30b80d35810d30390d3 else 0x1882d50232d500cad54206d50886d54046d500c6d50826d50226d55011d50311d52809d50489d54405d50905d54015d5))) else (if n<588 then (if n<586 then 0x4680d50b80d55810d50390d56808d50688d54818d50298d54058d500d8d50838d50238d54604d50984d54054d56202d5 else (if n<587 then 0x2809d74405d70905d74015d70115d7080dd7040dd72203d71083d71013d70213d7200bd7008bd76a00d55880d54a80d5 else 0x4604d70984d74054d7082cd76202d71882d70232d700cad74206d70886d74046d700c6d70826d70226d75011d70311d7)) else (if n<589 then 0x127516a00d75880d74a80d74680d70b80d75810d70390d76808d70688d74818d70298d74058d700d8d70838d70238d7 else (if n<590 then 0x105951045951203951013951640551190551044d51260351118351105351202b51240751110751104751044751202751 else 0x110753104753044753202753012753740151390151350151270151158151701151071151380951058951301951051951)))) else (if n<596 then (if n<593 then (if n<592 then 0x58953301953051953105953045953203953013953640553190553013553044d53260353118353105353202b53240753 else 0x260355118355105355202b55240755104755044755012755740153390153350153270153158153701153071153380953) else (if n<594 then 0x350155270155158155701155071155380955058955301955051955105955045955013955640555190555013555044d55 else (if n<595 then 0x203957640557190557013557044d57118357105357202b57240757110757104757044757202757012757740155390155 else 0x4c651282651032651740157390157350157270157158157701157071157380957058957301957051957105957045957))) else (if n<599 then (if n<597 then 0x72025138825132825126825113825170425106c25138225103a25130625102e251107251027251206a5100ea51504651 else (if n<598 then 0x26825313825370425306c25338225303a25330625302e253107253027253206a5300ea5350465304c653282653032653 else 0x26825513825570425506c25538225503a25530625502e255107255206a5550465504c655032655720253388253328253)) else (if n<600 then 0x70425706c25738225703a25730625702e257107257027257206a5700ea5750465704c657282657032657720255328255 else (if n<601 then 0xd845158445105c451682451072451486451056451407451017451086c51046c51720257388257328257268257138257 else 0x4704530d845358445305c453682453072453486453056453407453017453086c53046c536c04515904514d0451470451)))))
private def route_559_602 (n : Nat) := (if n<580 then route_559_580 n else route_580_602 n)
private def route_516_602 (n : Nat) := (if n<559 then route_516_559 n else route_559_602 n)
private def route_602_623 (n : Nat) := (if n<612 then (if n<607 then (if n<604 then (if n<603 then 0x86c57046c576c04555904554d04554704550d845505c455072455486455056455017455046c556c04535904534d0453 else 0x8e85144585110d8512238510938515904574d04574704570d845758445705c457682457072457056457407457017457) else (if n<605 then 0x24685308e85344585310d8532238530938536c08513888512c88512688510d885164485118c85126285109a851246851 else (if n<606 then 0x26285509a85508e85544585510d8552238550938556c08533888532c88532688530d885364485318c85326285309a853 else 0x64485718c85726285709a85724685708e85744585710d8572238570938576c08552c88552688550d885564485518c855))) else (if n<609 then (if n<608 then 0x72105159105153105147105113905146505111d0516230511930514270511170516c08573888572c88572688570d8857 else 0x11d05562305519305542705511705572105359105353105347105313905346505311d053623053193053427053117053) else (if n<610 then 0xba05172105759105753105747105713905746505711d057623057193057427057117057721055591055531055471055 else (if n<611 then 0x15c0516a20573920572b20572720570ba0573920556a20533920532b20532720530ba0536a20513920512b2051272051 else 0x46c05715c05774405558c05554c05546c05515c05574405358c05354c05346c05315c05374405158c05154c05146c051)))) else (if n<617 then (if n<614 then (if n<613 then 0x489d94405d90905d94015d90115d9080dd9040dd92203d91083d91013d90213d9200bd9008bd974405758c05754c057 else 0x984d94054d9082cd96202d91882d90232d900cad94206d90886d94046d900c6d90826d90226d95011d90311d92809d9) else (if n<615 then 0x6a00d95880d94a80d94680d90b80d95810d90390d96808d90688d94818d90298d94058d900d8d90838d90238d94604d9 else (if n<616 then 0x5011db0311db2809db0489db4405db0905db4015db0115db080ddb040ddb2203db1083db1013db0213db200bdb008bdb else 0x838db0238db4604db0984db4054db082cdb6202db1882db0232db00cadb4206db0886db4046db00c6db0826db0226db))) else (if n<620 then (if n<618 then 0x213dd200bdd008bdd6a00db5880db4a80db4680db0b80db5810db0390db6808db0688db4818db0298db4058db00d8db else (if n<619 then 0xc6dd0826dd0226dd5011dd0311dd2809dd0489dd4405dd0905dd4015dd0115dd080ddd040ddd2203dd1083dd1013dd else 0x298dd4058dd00d8dd0838dd0238dd4604dd0984dd4054dd082cdd6202dd1882dd0232dd00cadd4206dd0886dd4046dd)) else (if n<621 then 0x2407591107591047590447592027590127596a00dd5880dd4a80dd4680dd0b80dd5810dd0390dd6808dd0688dd4818dd else (if n<622 then 0x380959058959301959051959105959045959203959013959640559190559013559044d59260359118359105359202b59 else 0x11835b10535b202b5b24075b11075b10475b04475b20275b01275b740159390159350159270159158159701159071159)))))
private def route_623_645 (n : Nat) := (if n<634 then (if n<628 then (if n<625 then (if n<624 then 0x15815b70115b07115b38095b05895b30195b05195b10595b04595b20395b01395b64055b19055b01355b044d5b26035b else 0x1355d044d5d26035d11835d10535d202b5d24075d11075d10475d04475d20275d01275d74015b39015b35015b27015b) else (if n<626 then 0x39015d35015d27015d15815d70115d07115d38095d05895d30195d05195d10595d04595d20395d01395d64055d19055d else (if n<627 then 0x13825970425906c25938225903a25930625902e259107259027259206a5900ea5950465904c65928265903265974015d else 0x38225b03a25b30625b02e25b10725b02725b206a5b00ea5b50465b04c65b28265b03265b720259388259328259268259))) else (if n<631 then (if n<629 then 0x2e25d10725d02725d206a5d00ea5d50465d04c65d28265d03265d72025b38825b32825b26825b13825b70425b06c25b else (if n<630 then 0x486459056459407459017459086c59046c5972025d38825d32825d26825d13825d70425d06c25d38225d03a25d30625d else 0x7245b48645b05645b40745b01745b086c5b046c5b6c04595904594d04594704590d845958445905c459682459072459)) else (if n<632 then 0x68245d07245d48645d05645d40745d01745d086c5d046c5d6c045b59045b4d045b47045b0d845b58445b05c45b68245b else (if n<633 then 0x18c85926285909a85924685908e85944585910d8592238590938596c045d59045d4d045d47045d0d845d58445d05c45d else 0x64485b18c85b26285b09a85b24685b08e85b44585b10d85b22385b09385b6c08593888592c88592688590d8859644859)))) else (if n<639 then (if n<636 then (if n<635 then 0xd885d64485d18c85d26285d09a85d24685d08e85d44585d10d85d22385d09385d6c085b38885b2c885b26885b0d885b else 0x11705b72105959105953105947105913905946505911d0596230591930594270591170596c085d38885d2c885d26885d) else (if n<637 then 0x46505d11d05d62305d19305d42705d11705d72105b59105b53105b47105b13905b46505b11d05b62305b19305b42705b else (if n<638 then 0x2b205d0ba05d6a205b39205b2b205b27205b0ba05b6a20593920592b20592720590ba05972105d53105d47105d13905d else 0x58c05d54c05d46c05d15c05d74405b58c05b54c05b46c05b15c05b74405958c05954c05946c05915c0596a205d39205d))) else (if n<642 then (if n<640 then 0x5481c700009a01d4c5062cc51832c5604ac52b01c55481c500005801d4c3062cc31832c3604ac32b01c35481c374405d else (if n<641 then 0x194603545184d4506534501ab45000158000152603543184d4306534301ab4301d4c7062cc71832c7604ac72b01c7 else 0x3298454d184332984300020e00020c5306472c86475306452c86455306432c8643603547184d4706534701ab4700019a)) else (if n<643 then 0x4183560474ae04700041400051a3560454ae0450004120005183560434ae0430005940005524d18473298474d1845 else (if n<644 then 0x62ccb1832cb604acb2b01cb5481cb01d4c9062cc91832c9604ac92b01c95481c9000a8e000a4c00088e00084c00041a else 0x184d4906534901ab4901d4cf062ccf1832cf604acf2b01cf5481cf01d4cd062ccd1832cd604acd2b01cd5481cd01d4cb)))))
private def route_602_645 (n : Nat) := (if n<623 then route_602_623 n else route_623_645 n)
private def route_645_667 (n : Nat) := (if n<656 then (if n<650 then (if n<647 then (if n<646 then 0x53064f2c864f53064d2c864d53064b5306492c864960354f184d4f06534f01ab4f60354d184d4d06534d01ab4d603549 else 0x2b01d15481d135604f4ae04f35604d4ae04d4ae04b3560494ae0494d184f32984f4d184d32984d32984b4d1849329849) else (if n<648 then 0x1d4d5062cd51832d5604ad52b01d55481d501d4d3062cd31832d3604ad32b01d35481d301d4d1062cd11832d1604ad1 else (if n<649 then 0x6535501ab55603553184d5306535301ab53603551184d5106535101ab5101d4d7062cd71832d7604ad72b01d75481d7 else 0x4d18513298515306572c86575306552c86555306532c86535306512c8651603557184d5706535701ab57603555184d55))) else (if n<653 then (if n<651 then 0x604ad92b01d95481d93560574ae0573560554ae0553560534ae0533560514ae0514d18573298574d18554d1853329853 else (if n<652 then 0x1ab5901d4dd062cdd1832dd604add2b01dd5481dd01d4db062cdb1832db604adb2b01db5481db01d4d9062cd91832d9 else 0x2c865d53065b2c865b5306592c865960355d184d5d06535d01ab5d60355b184d5b06535b01ab5b603559184d59065359)) else (if n<654 then 0x5600004e00005035605d4ae05d35605b4ae05b3560594ae0594d185d32985d4d185b32985b4d185932985953065d else (if n<655 then 0x15c0000d80000da0000d20000d40000cc0000ce00009800009c00009200009600008c00009000005a00005c000054 else 0x2ce00028c00029000024e0002500001d20001d40001d80001da00019200019600019800019c00015400015600015a)))) else (if n<661 then (if n<658 then (if n<657 then 0x55600055a00055c0004d80004da0004d20004d400049800049c00049200049600045a00045c0004540004560002cc else 0xa500008cc0008ce00088c00089000084e0008500005d20005d40005d80005da00059200059600059800059c000554) else (if n<659 then 0x109000108e00105c00105600105000101c00101a00101600101400101000100e000acc000ace000a8c000a90000a4e else (if n<660 then 0x119400119c00119a00115600115c00111600111400111c00111a0010dc0010d60010d000109c00109a001096001094 else 0x149400145c00145600141c00141a0014160014140012d000129000128e00125000121000120e0011d60011dc001196))) else (if n<664 then (if n<662 then 0x15dc00159600159400159c00159a00155600155c00151600151400151c00151a0014dc0014d600149c00149a001496 else (if n<663 then 0x201800201200200c001ad0001a90001a8e001a50001a10001a0e0018d000189000188e00185000181000180e0015d6 else 0x255800251200251800245800245200241800241200224c00220c00215200215800211200211800205800205200204c)) else (if n<665 then 0x5ac0005240005660004aa0004640003280003220003aa0002ac000364000266002a4c002a0c00284c00280c002552 else (if n<666 then 0x95e0007a000075e0005a000055e0004a000045e0002a000025e000a28000a220009a800096200072c00072600052a else 0x680000b20000720000b00000700000ae00006e000ea0000e5e000da0000d5e000ba0000b5e000aa0000a5e0009a0)))))
private def route_667_689 (n : Nat) := (if n<678 then (if n<672 then (if n<669 then (if n<668 then 0x36c0003723f5ec375bec300026a0002703ef5c373edc36df3c300016800016e0000ec00006c0000ea00006a0000e8 else 0x3b23f5ec575bec50002a40002b03ef5c56df3c55f6bc50001a20001ae0000e60000a60000e40000a40000e20000a2) else (if n<670 then 0x2720001ea00016a0001ec00016c0001b00001700001b20001720003e60003ec0002e40002ea0001e20001e80003a6 else (if n<671 then 0x3e40003ea0002e60002ec0003a40003b05ebf450002a60002b20001e40001a40001e60001a600036a00037000026c else 0x4b20004720004b00004700003e20003e80003a20003ae0002e20002a200036800036e0002e80002680002ae00026e))) else (if n<675 then (if n<673 then 0x7a60007b20006a40006b00004e60004a60004e40004a400076c00077200066a0006700004ec00046c0004ea00046a else (if n<674 then 0x5a600076a00077000066c0006720005ea00056a00056c0005b00005700005b20005720007e60007ec0006e40006ea else 0x96e0008e80008680008ae00086e0007e40007ea0006e60006ec0007a40007b00006a60006b20005e40005a40005e6)) else (if n<676 then 0xbae000ae2000aa2000b68000b6e000ae8000a68000aae000a6e0009e20009e80009a20009ae0008e20008a2000968 else (if n<677 then 0x112e0011280010f20010320010f00010300010ee00102e0010ac00102c0010aa00102a001028000be2000be8000ba2 else 0x75becb0012703ef5cb73edcb6df3cb00116e00107200107000106e00133200132c00123000122a73edc96df3c95f6bc9)))) else (if n<683 then (if n<680 then (if n<679 then 0x122c0011f00011300011f20011320011aa00112a0011ac00112c0013f20012f00013ac75becd0012b00012aa001372 else 0x13f00013b00013aa6bdf4d0012b20012ac0013700012720011b00011700011b200117200133000132a6bdf49001232) else (if n<681 then 0x14f00014300014ac00142c0014aa00142a0013ee0013ae0013a80012ae00132e0013280012ee00122e0012a8001228 else (if n<682 then 0x152c0017f20016f00017b20017ac0016b00016aa0016700014b200147000173200172c00163000162a0014f2001432 else 0x16ac0017700016720015b000157000157200173000172a00162c0015f00015300015f20015320015aa00152a0015ac))) else (if n<686 then (if n<684 then 0x19ee0019ae0019a800196e0018ae00186e00192e0019280018ee00182e0018a80018280017f00016f20017b00017aa else (if n<685 then 0x2064002024002062002022001bee001bae001ba8001b6e001aae001a6e001b2e001b28001aee001a2e001aa8001a28 else 0x22643ef5d373edd36df3d35f6bd30021620023263f5ed175bed100222473edd16df3d15f6bd1002122002066002026)) else (if n<687 then 0x5ebf530022660023246bdf515ebf5100222600216400212400216600212675bed573edd56df3d50023663f5ed375bed3 else (if n<688 then 0x25660025260027660026640027260026240024660024260024640024240023620023220022620022220023646bdf53 else 0x3f5ed9002b62002b22002a62002a22002962002922002862002822002764002666002724002626002564002524)))))
private def route_645_689 (n : Nat) := (if n<667 then route_645_667 n else route_667_689 n)
private def route_602_689 (n : Nat) := (if n<645 then route_602_645 n else route_645_689 n)
private def route_516_689 (n : Nat) := (if n<602 then route_516_602 n else route_602_689 n)
private def route_344_689 (n : Nat) := (if n<516 then route_344_516 n else route_516_689 n)
private def route_0_689 (n : Nat) := (if n<344 then route_0_344 n else route_344_689 n)
private def router (n : Nat) : Nat := route_0_689 n
private def route (i : Nat) := ((router (i/16)) >>> (24*(i%16)))%16777216
private def routeOK (i : Nat) := if i<11023 then soundRule (route i) && (source (route i) &&& (sourceClause i ||| fixed) == source (route i)) else true
def span (P : Nat → Prop) (s : Nat) : Nat → Prop
  | 0 => P s
  | n+1 => span P s n ∧ span P (s+2^n) n

theorem of_span (P : Nat → Prop) (n s i : Nat) (h : span P s n)
    (lo : s ≤ i) (hi : i < s+2^n) : P i := by
  induction n generalizing s with
  | zero =>
    have eq : s=i := by simp at hi; omega
    exact eq ▸ h
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases left : i < s+2^n
    · exact ih s h.1 lo left
    · exact ih _ h.2 (by omega) (by omega)


def scan (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => p lo
  | n+1 => scan p lo n && scan p (lo+2^n) n
theorem fromScan (p : Nat → Bool) (lo n : Nat) (h : scan p lo n=true) :
    span (fun i => p i=true) lo n := by
  induction n generalizing lo with
  | zero => exact h
  | succ n ih =>
    change (scan p lo n && scan p (lo+2^n) n)=true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨ih _ h.1, ih _ h.2⟩
private theorem checked0 : span (fun i => routeOK i=true) 0 5 := fromScan routeOK 0 5 (by decide +kernel)
private theorem checked32 : span (fun i => routeOK i=true) 32 5 := fromScan routeOK 32 5 (by decide +kernel)
private theorem checked64 : span (fun i => routeOK i=true) 64 5 := fromScan routeOK 64 5 (by decide +kernel)
private theorem checked96 : span (fun i => routeOK i=true) 96 5 := fromScan routeOK 96 5 (by decide +kernel)
private theorem checked128 : span (fun i => routeOK i=true) 128 5 := fromScan routeOK 128 5 (by decide +kernel)
private theorem checked160 : span (fun i => routeOK i=true) 160 5 := fromScan routeOK 160 5 (by decide +kernel)
private theorem checked192 : span (fun i => routeOK i=true) 192 5 := fromScan routeOK 192 5 (by decide +kernel)
private theorem checked224 : span (fun i => routeOK i=true) 224 5 := fromScan routeOK 224 5 (by decide +kernel)
private theorem checked256 : span (fun i => routeOK i=true) 256 5 := fromScan routeOK 256 5 (by decide +kernel)
private theorem checked288 : span (fun i => routeOK i=true) 288 5 := fromScan routeOK 288 5 (by decide +kernel)
private theorem checked320 : span (fun i => routeOK i=true) 320 5 := fromScan routeOK 320 5 (by decide +kernel)
private theorem checked352 : span (fun i => routeOK i=true) 352 5 := fromScan routeOK 352 5 (by decide +kernel)
private theorem checked384 : span (fun i => routeOK i=true) 384 5 := fromScan routeOK 384 5 (by decide +kernel)
private theorem checked416 : span (fun i => routeOK i=true) 416 5 := fromScan routeOK 416 5 (by decide +kernel)
private theorem checked448 : span (fun i => routeOK i=true) 448 5 := fromScan routeOK 448 5 (by decide +kernel)
private theorem checked480 : span (fun i => routeOK i=true) 480 5 := fromScan routeOK 480 5 (by decide +kernel)
private theorem checked512 : span (fun i => routeOK i=true) 512 5 := fromScan routeOK 512 5 (by decide +kernel)
private theorem checked544 : span (fun i => routeOK i=true) 544 5 := fromScan routeOK 544 5 (by decide +kernel)
private theorem checked576 : span (fun i => routeOK i=true) 576 5 := fromScan routeOK 576 5 (by decide +kernel)
private theorem checked608 : span (fun i => routeOK i=true) 608 5 := fromScan routeOK 608 5 (by decide +kernel)
private theorem checked640 : span (fun i => routeOK i=true) 640 5 := fromScan routeOK 640 5 (by decide +kernel)
private theorem checked672 : span (fun i => routeOK i=true) 672 5 := fromScan routeOK 672 5 (by decide +kernel)
private theorem checked704 : span (fun i => routeOK i=true) 704 5 := fromScan routeOK 704 5 (by decide +kernel)
private theorem checked736 : span (fun i => routeOK i=true) 736 5 := fromScan routeOK 736 5 (by decide +kernel)
private theorem checked768 : span (fun i => routeOK i=true) 768 5 := fromScan routeOK 768 5 (by decide +kernel)
private theorem checked800 : span (fun i => routeOK i=true) 800 5 := fromScan routeOK 800 5 (by decide +kernel)
private theorem checked832 : span (fun i => routeOK i=true) 832 5 := fromScan routeOK 832 5 (by decide +kernel)
private theorem checked864 : span (fun i => routeOK i=true) 864 5 := fromScan routeOK 864 5 (by decide +kernel)
private theorem checked896 : span (fun i => routeOK i=true) 896 5 := fromScan routeOK 896 5 (by decide +kernel)
private theorem checked928 : span (fun i => routeOK i=true) 928 5 := fromScan routeOK 928 5 (by decide +kernel)
private theorem checked960 : span (fun i => routeOK i=true) 960 5 := fromScan routeOK 960 5 (by decide +kernel)
private theorem checked992 : span (fun i => routeOK i=true) 992 5 := fromScan routeOK 992 5 (by decide +kernel)
private theorem checked1024 : span (fun i => routeOK i=true) 1024 5 := fromScan routeOK 1024 5 (by decide +kernel)
private theorem checked1056 : span (fun i => routeOK i=true) 1056 5 := fromScan routeOK 1056 5 (by decide +kernel)
private theorem checked1088 : span (fun i => routeOK i=true) 1088 5 := fromScan routeOK 1088 5 (by decide +kernel)
private theorem checked1120 : span (fun i => routeOK i=true) 1120 5 := fromScan routeOK 1120 5 (by decide +kernel)
private theorem checked1152 : span (fun i => routeOK i=true) 1152 5 := fromScan routeOK 1152 5 (by decide +kernel)
private theorem checked1184 : span (fun i => routeOK i=true) 1184 5 := fromScan routeOK 1184 5 (by decide +kernel)
private theorem checked1216 : span (fun i => routeOK i=true) 1216 5 := fromScan routeOK 1216 5 (by decide +kernel)
private theorem checked1248 : span (fun i => routeOK i=true) 1248 5 := fromScan routeOK 1248 5 (by decide +kernel)
private theorem checked1280 : span (fun i => routeOK i=true) 1280 5 := fromScan routeOK 1280 5 (by decide +kernel)
private theorem checked1312 : span (fun i => routeOK i=true) 1312 5 := fromScan routeOK 1312 5 (by decide +kernel)
private theorem checked1344 : span (fun i => routeOK i=true) 1344 5 := fromScan routeOK 1344 5 (by decide +kernel)
private theorem checked1376 : span (fun i => routeOK i=true) 1376 5 := fromScan routeOK 1376 5 (by decide +kernel)
private theorem checked1408 : span (fun i => routeOK i=true) 1408 5 := fromScan routeOK 1408 5 (by decide +kernel)
private theorem checked1440 : span (fun i => routeOK i=true) 1440 5 := fromScan routeOK 1440 5 (by decide +kernel)
private theorem checked1472 : span (fun i => routeOK i=true) 1472 5 := fromScan routeOK 1472 5 (by decide +kernel)
private theorem checked1504 : span (fun i => routeOK i=true) 1504 5 := fromScan routeOK 1504 5 (by decide +kernel)
private theorem checked1536 : span (fun i => routeOK i=true) 1536 5 := fromScan routeOK 1536 5 (by decide +kernel)
private theorem checked1568 : span (fun i => routeOK i=true) 1568 5 := fromScan routeOK 1568 5 (by decide +kernel)
private theorem checked1600 : span (fun i => routeOK i=true) 1600 5 := fromScan routeOK 1600 5 (by decide +kernel)
private theorem checked1632 : span (fun i => routeOK i=true) 1632 5 := fromScan routeOK 1632 5 (by decide +kernel)
private theorem checked1664 : span (fun i => routeOK i=true) 1664 5 := fromScan routeOK 1664 5 (by decide +kernel)
private theorem checked1696 : span (fun i => routeOK i=true) 1696 5 := fromScan routeOK 1696 5 (by decide +kernel)
private theorem checked1728 : span (fun i => routeOK i=true) 1728 5 := fromScan routeOK 1728 5 (by decide +kernel)
private theorem checked1760 : span (fun i => routeOK i=true) 1760 5 := fromScan routeOK 1760 5 (by decide +kernel)
private theorem checked1792 : span (fun i => routeOK i=true) 1792 5 := fromScan routeOK 1792 5 (by decide +kernel)
private theorem checked1824 : span (fun i => routeOK i=true) 1824 5 := fromScan routeOK 1824 5 (by decide +kernel)
private theorem checked1856 : span (fun i => routeOK i=true) 1856 5 := fromScan routeOK 1856 5 (by decide +kernel)
private theorem checked1888 : span (fun i => routeOK i=true) 1888 5 := fromScan routeOK 1888 5 (by decide +kernel)
private theorem checked1920 : span (fun i => routeOK i=true) 1920 5 := fromScan routeOK 1920 5 (by decide +kernel)
private theorem checked1952 : span (fun i => routeOK i=true) 1952 5 := fromScan routeOK 1952 5 (by decide +kernel)
private theorem checked1984 : span (fun i => routeOK i=true) 1984 5 := fromScan routeOK 1984 5 (by decide +kernel)
private theorem checked2016 : span (fun i => routeOK i=true) 2016 5 := fromScan routeOK 2016 5 (by decide +kernel)
private theorem checked2048 : span (fun i => routeOK i=true) 2048 5 := fromScan routeOK 2048 5 (by decide +kernel)
private theorem checked2080 : span (fun i => routeOK i=true) 2080 5 := fromScan routeOK 2080 5 (by decide +kernel)
private theorem checked2112 : span (fun i => routeOK i=true) 2112 5 := fromScan routeOK 2112 5 (by decide +kernel)
private theorem checked2144 : span (fun i => routeOK i=true) 2144 5 := fromScan routeOK 2144 5 (by decide +kernel)
private theorem checked2176 : span (fun i => routeOK i=true) 2176 5 := fromScan routeOK 2176 5 (by decide +kernel)
private theorem checked2208 : span (fun i => routeOK i=true) 2208 5 := fromScan routeOK 2208 5 (by decide +kernel)
private theorem checked2240 : span (fun i => routeOK i=true) 2240 5 := fromScan routeOK 2240 5 (by decide +kernel)
private theorem checked2272 : span (fun i => routeOK i=true) 2272 5 := fromScan routeOK 2272 5 (by decide +kernel)
private theorem checked2304 : span (fun i => routeOK i=true) 2304 5 := fromScan routeOK 2304 5 (by decide +kernel)
private theorem checked2336 : span (fun i => routeOK i=true) 2336 5 := fromScan routeOK 2336 5 (by decide +kernel)
private theorem checked2368 : span (fun i => routeOK i=true) 2368 5 := fromScan routeOK 2368 5 (by decide +kernel)
private theorem checked2400 : span (fun i => routeOK i=true) 2400 5 := fromScan routeOK 2400 5 (by decide +kernel)
private theorem checked2432 : span (fun i => routeOK i=true) 2432 5 := fromScan routeOK 2432 5 (by decide +kernel)
private theorem checked2464 : span (fun i => routeOK i=true) 2464 5 := fromScan routeOK 2464 5 (by decide +kernel)
private theorem checked2496 : span (fun i => routeOK i=true) 2496 5 := fromScan routeOK 2496 5 (by decide +kernel)
private theorem checked2528 : span (fun i => routeOK i=true) 2528 5 := fromScan routeOK 2528 5 (by decide +kernel)
private theorem checked2560 : span (fun i => routeOK i=true) 2560 5 := fromScan routeOK 2560 5 (by decide +kernel)
private theorem checked2592 : span (fun i => routeOK i=true) 2592 5 := fromScan routeOK 2592 5 (by decide +kernel)
private theorem checked2624 : span (fun i => routeOK i=true) 2624 5 := fromScan routeOK 2624 5 (by decide +kernel)
private theorem checked2656 : span (fun i => routeOK i=true) 2656 5 := fromScan routeOK 2656 5 (by decide +kernel)
private theorem checked2688 : span (fun i => routeOK i=true) 2688 5 := fromScan routeOK 2688 5 (by decide +kernel)
private theorem checked2720 : span (fun i => routeOK i=true) 2720 5 := fromScan routeOK 2720 5 (by decide +kernel)
private theorem checked2752 : span (fun i => routeOK i=true) 2752 5 := fromScan routeOK 2752 5 (by decide +kernel)
private theorem checked2784 : span (fun i => routeOK i=true) 2784 5 := fromScan routeOK 2784 5 (by decide +kernel)
private theorem checked2816 : span (fun i => routeOK i=true) 2816 5 := fromScan routeOK 2816 5 (by decide +kernel)
private theorem checked2848 : span (fun i => routeOK i=true) 2848 5 := fromScan routeOK 2848 5 (by decide +kernel)
private theorem checked2880 : span (fun i => routeOK i=true) 2880 5 := fromScan routeOK 2880 5 (by decide +kernel)
private theorem checked2912 : span (fun i => routeOK i=true) 2912 5 := fromScan routeOK 2912 5 (by decide +kernel)
private theorem checked2944 : span (fun i => routeOK i=true) 2944 5 := fromScan routeOK 2944 5 (by decide +kernel)
private theorem checked2976 : span (fun i => routeOK i=true) 2976 5 := fromScan routeOK 2976 5 (by decide +kernel)
private theorem checked3008 : span (fun i => routeOK i=true) 3008 5 := fromScan routeOK 3008 5 (by decide +kernel)
private theorem checked3040 : span (fun i => routeOK i=true) 3040 5 := fromScan routeOK 3040 5 (by decide +kernel)
private theorem checked3072 : span (fun i => routeOK i=true) 3072 5 := fromScan routeOK 3072 5 (by decide +kernel)
private theorem checked3104 : span (fun i => routeOK i=true) 3104 5 := fromScan routeOK 3104 5 (by decide +kernel)
private theorem checked3136 : span (fun i => routeOK i=true) 3136 5 := fromScan routeOK 3136 5 (by decide +kernel)
private theorem checked3168 : span (fun i => routeOK i=true) 3168 5 := fromScan routeOK 3168 5 (by decide +kernel)
private theorem checked3200 : span (fun i => routeOK i=true) 3200 5 := fromScan routeOK 3200 5 (by decide +kernel)
private theorem checked3232 : span (fun i => routeOK i=true) 3232 5 := fromScan routeOK 3232 5 (by decide +kernel)
private theorem checked3264 : span (fun i => routeOK i=true) 3264 5 := fromScan routeOK 3264 5 (by decide +kernel)
private theorem checked3296 : span (fun i => routeOK i=true) 3296 5 := fromScan routeOK 3296 5 (by decide +kernel)
private theorem checked3328 : span (fun i => routeOK i=true) 3328 5 := fromScan routeOK 3328 5 (by decide +kernel)
private theorem checked3360 : span (fun i => routeOK i=true) 3360 5 := fromScan routeOK 3360 5 (by decide +kernel)
private theorem checked3392 : span (fun i => routeOK i=true) 3392 5 := fromScan routeOK 3392 5 (by decide +kernel)
private theorem checked3424 : span (fun i => routeOK i=true) 3424 5 := fromScan routeOK 3424 5 (by decide +kernel)
private theorem checked3456 : span (fun i => routeOK i=true) 3456 5 := fromScan routeOK 3456 5 (by decide +kernel)
private theorem checked3488 : span (fun i => routeOK i=true) 3488 5 := fromScan routeOK 3488 5 (by decide +kernel)
private theorem checked3520 : span (fun i => routeOK i=true) 3520 5 := fromScan routeOK 3520 5 (by decide +kernel)
private theorem checked3552 : span (fun i => routeOK i=true) 3552 5 := fromScan routeOK 3552 5 (by decide +kernel)
private theorem checked3584 : span (fun i => routeOK i=true) 3584 5 := fromScan routeOK 3584 5 (by decide +kernel)
private theorem checked3616 : span (fun i => routeOK i=true) 3616 5 := fromScan routeOK 3616 5 (by decide +kernel)
private theorem checked3648 : span (fun i => routeOK i=true) 3648 5 := fromScan routeOK 3648 5 (by decide +kernel)
private theorem checked3680 : span (fun i => routeOK i=true) 3680 5 := fromScan routeOK 3680 5 (by decide +kernel)
private theorem checked3712 : span (fun i => routeOK i=true) 3712 5 := fromScan routeOK 3712 5 (by decide +kernel)
private theorem checked3744 : span (fun i => routeOK i=true) 3744 5 := fromScan routeOK 3744 5 (by decide +kernel)
private theorem checked3776 : span (fun i => routeOK i=true) 3776 5 := fromScan routeOK 3776 5 (by decide +kernel)
private theorem checked3808 : span (fun i => routeOK i=true) 3808 5 := fromScan routeOK 3808 5 (by decide +kernel)
private theorem checked3840 : span (fun i => routeOK i=true) 3840 5 := fromScan routeOK 3840 5 (by decide +kernel)
private theorem checked3872 : span (fun i => routeOK i=true) 3872 5 := fromScan routeOK 3872 5 (by decide +kernel)
private theorem checked3904 : span (fun i => routeOK i=true) 3904 5 := fromScan routeOK 3904 5 (by decide +kernel)
private theorem checked3936 : span (fun i => routeOK i=true) 3936 5 := fromScan routeOK 3936 5 (by decide +kernel)
private theorem checked3968 : span (fun i => routeOK i=true) 3968 5 := fromScan routeOK 3968 5 (by decide +kernel)
private theorem checked4000 : span (fun i => routeOK i=true) 4000 5 := fromScan routeOK 4000 5 (by decide +kernel)
private theorem checked4032 : span (fun i => routeOK i=true) 4032 5 := fromScan routeOK 4032 5 (by decide +kernel)
private theorem checked4064 : span (fun i => routeOK i=true) 4064 5 := fromScan routeOK 4064 5 (by decide +kernel)
private theorem checked4096 : span (fun i => routeOK i=true) 4096 5 := fromScan routeOK 4096 5 (by decide +kernel)
private theorem checked4128 : span (fun i => routeOK i=true) 4128 5 := fromScan routeOK 4128 5 (by decide +kernel)
private theorem checked4160 : span (fun i => routeOK i=true) 4160 5 := fromScan routeOK 4160 5 (by decide +kernel)
private theorem checked4192 : span (fun i => routeOK i=true) 4192 5 := fromScan routeOK 4192 5 (by decide +kernel)
private theorem checked4224 : span (fun i => routeOK i=true) 4224 5 := fromScan routeOK 4224 5 (by decide +kernel)
private theorem checked4256 : span (fun i => routeOK i=true) 4256 5 := fromScan routeOK 4256 5 (by decide +kernel)
private theorem checked4288 : span (fun i => routeOK i=true) 4288 5 := fromScan routeOK 4288 5 (by decide +kernel)
private theorem checked4320 : span (fun i => routeOK i=true) 4320 5 := fromScan routeOK 4320 5 (by decide +kernel)
private theorem checked4352 : span (fun i => routeOK i=true) 4352 5 := fromScan routeOK 4352 5 (by decide +kernel)
private theorem checked4384 : span (fun i => routeOK i=true) 4384 5 := fromScan routeOK 4384 5 (by decide +kernel)
private theorem checked4416 : span (fun i => routeOK i=true) 4416 5 := fromScan routeOK 4416 5 (by decide +kernel)
private theorem checked4448 : span (fun i => routeOK i=true) 4448 5 := fromScan routeOK 4448 5 (by decide +kernel)
private theorem checked4480 : span (fun i => routeOK i=true) 4480 5 := fromScan routeOK 4480 5 (by decide +kernel)
private theorem checked4512 : span (fun i => routeOK i=true) 4512 5 := fromScan routeOK 4512 5 (by decide +kernel)
private theorem checked4544 : span (fun i => routeOK i=true) 4544 5 := fromScan routeOK 4544 5 (by decide +kernel)
private theorem checked4576 : span (fun i => routeOK i=true) 4576 5 := fromScan routeOK 4576 5 (by decide +kernel)
private theorem checked4608 : span (fun i => routeOK i=true) 4608 5 := fromScan routeOK 4608 5 (by decide +kernel)
private theorem checked4640 : span (fun i => routeOK i=true) 4640 5 := fromScan routeOK 4640 5 (by decide +kernel)
private theorem checked4672 : span (fun i => routeOK i=true) 4672 5 := fromScan routeOK 4672 5 (by decide +kernel)
private theorem checked4704 : span (fun i => routeOK i=true) 4704 5 := fromScan routeOK 4704 5 (by decide +kernel)
private theorem checked4736 : span (fun i => routeOK i=true) 4736 5 := fromScan routeOK 4736 5 (by decide +kernel)
private theorem checked4768 : span (fun i => routeOK i=true) 4768 5 := fromScan routeOK 4768 5 (by decide +kernel)
private theorem checked4800 : span (fun i => routeOK i=true) 4800 5 := fromScan routeOK 4800 5 (by decide +kernel)
private theorem checked4832 : span (fun i => routeOK i=true) 4832 5 := fromScan routeOK 4832 5 (by decide +kernel)
private theorem checked4864 : span (fun i => routeOK i=true) 4864 5 := fromScan routeOK 4864 5 (by decide +kernel)
private theorem checked4896 : span (fun i => routeOK i=true) 4896 5 := fromScan routeOK 4896 5 (by decide +kernel)
private theorem checked4928 : span (fun i => routeOK i=true) 4928 5 := fromScan routeOK 4928 5 (by decide +kernel)
private theorem checked4960 : span (fun i => routeOK i=true) 4960 5 := fromScan routeOK 4960 5 (by decide +kernel)
private theorem checked4992 : span (fun i => routeOK i=true) 4992 5 := fromScan routeOK 4992 5 (by decide +kernel)
private theorem checked5024 : span (fun i => routeOK i=true) 5024 5 := fromScan routeOK 5024 5 (by decide +kernel)
private theorem checked5056 : span (fun i => routeOK i=true) 5056 5 := fromScan routeOK 5056 5 (by decide +kernel)
private theorem checked5088 : span (fun i => routeOK i=true) 5088 5 := fromScan routeOK 5088 5 (by decide +kernel)
private theorem checked5120 : span (fun i => routeOK i=true) 5120 5 := fromScan routeOK 5120 5 (by decide +kernel)
private theorem checked5152 : span (fun i => routeOK i=true) 5152 5 := fromScan routeOK 5152 5 (by decide +kernel)
private theorem checked5184 : span (fun i => routeOK i=true) 5184 5 := fromScan routeOK 5184 5 (by decide +kernel)
private theorem checked5216 : span (fun i => routeOK i=true) 5216 5 := fromScan routeOK 5216 5 (by decide +kernel)
private theorem checked5248 : span (fun i => routeOK i=true) 5248 5 := fromScan routeOK 5248 5 (by decide +kernel)
private theorem checked5280 : span (fun i => routeOK i=true) 5280 5 := fromScan routeOK 5280 5 (by decide +kernel)
private theorem checked5312 : span (fun i => routeOK i=true) 5312 5 := fromScan routeOK 5312 5 (by decide +kernel)
private theorem checked5344 : span (fun i => routeOK i=true) 5344 5 := fromScan routeOK 5344 5 (by decide +kernel)
private theorem checked5376 : span (fun i => routeOK i=true) 5376 5 := fromScan routeOK 5376 5 (by decide +kernel)
private theorem checked5408 : span (fun i => routeOK i=true) 5408 5 := fromScan routeOK 5408 5 (by decide +kernel)
private theorem checked5440 : span (fun i => routeOK i=true) 5440 5 := fromScan routeOK 5440 5 (by decide +kernel)
private theorem checked5472 : span (fun i => routeOK i=true) 5472 5 := fromScan routeOK 5472 5 (by decide +kernel)
private theorem checked5504 : span (fun i => routeOK i=true) 5504 5 := fromScan routeOK 5504 5 (by decide +kernel)
private theorem checked5536 : span (fun i => routeOK i=true) 5536 5 := fromScan routeOK 5536 5 (by decide +kernel)
private theorem checked5568 : span (fun i => routeOK i=true) 5568 5 := fromScan routeOK 5568 5 (by decide +kernel)
private theorem checked5600 : span (fun i => routeOK i=true) 5600 5 := fromScan routeOK 5600 5 (by decide +kernel)
private theorem checked5632 : span (fun i => routeOK i=true) 5632 5 := fromScan routeOK 5632 5 (by decide +kernel)
private theorem checked5664 : span (fun i => routeOK i=true) 5664 5 := fromScan routeOK 5664 5 (by decide +kernel)
private theorem checked5696 : span (fun i => routeOK i=true) 5696 5 := fromScan routeOK 5696 5 (by decide +kernel)
private theorem checked5728 : span (fun i => routeOK i=true) 5728 5 := fromScan routeOK 5728 5 (by decide +kernel)
private theorem checked5760 : span (fun i => routeOK i=true) 5760 5 := fromScan routeOK 5760 5 (by decide +kernel)
private theorem checked5792 : span (fun i => routeOK i=true) 5792 5 := fromScan routeOK 5792 5 (by decide +kernel)
private theorem checked5824 : span (fun i => routeOK i=true) 5824 5 := fromScan routeOK 5824 5 (by decide +kernel)
private theorem checked5856 : span (fun i => routeOK i=true) 5856 5 := fromScan routeOK 5856 5 (by decide +kernel)
private theorem checked5888 : span (fun i => routeOK i=true) 5888 5 := fromScan routeOK 5888 5 (by decide +kernel)
private theorem checked5920 : span (fun i => routeOK i=true) 5920 5 := fromScan routeOK 5920 5 (by decide +kernel)
private theorem checked5952 : span (fun i => routeOK i=true) 5952 5 := fromScan routeOK 5952 5 (by decide +kernel)
private theorem checked5984 : span (fun i => routeOK i=true) 5984 5 := fromScan routeOK 5984 5 (by decide +kernel)
private theorem checked6016 : span (fun i => routeOK i=true) 6016 5 := fromScan routeOK 6016 5 (by decide +kernel)
private theorem checked6048 : span (fun i => routeOK i=true) 6048 5 := fromScan routeOK 6048 5 (by decide +kernel)
private theorem checked6080 : span (fun i => routeOK i=true) 6080 5 := fromScan routeOK 6080 5 (by decide +kernel)
private theorem checked6112 : span (fun i => routeOK i=true) 6112 5 := fromScan routeOK 6112 5 (by decide +kernel)
private theorem checked6144 : span (fun i => routeOK i=true) 6144 5 := fromScan routeOK 6144 5 (by decide +kernel)
private theorem checked6176 : span (fun i => routeOK i=true) 6176 5 := fromScan routeOK 6176 5 (by decide +kernel)
private theorem checked6208 : span (fun i => routeOK i=true) 6208 5 := fromScan routeOK 6208 5 (by decide +kernel)
private theorem checked6240 : span (fun i => routeOK i=true) 6240 5 := fromScan routeOK 6240 5 (by decide +kernel)
private theorem checked6272 : span (fun i => routeOK i=true) 6272 5 := fromScan routeOK 6272 5 (by decide +kernel)
private theorem checked6304 : span (fun i => routeOK i=true) 6304 5 := fromScan routeOK 6304 5 (by decide +kernel)
private theorem checked6336 : span (fun i => routeOK i=true) 6336 5 := fromScan routeOK 6336 5 (by decide +kernel)
private theorem checked6368 : span (fun i => routeOK i=true) 6368 5 := fromScan routeOK 6368 5 (by decide +kernel)
private theorem checked6400 : span (fun i => routeOK i=true) 6400 5 := fromScan routeOK 6400 5 (by decide +kernel)
private theorem checked6432 : span (fun i => routeOK i=true) 6432 5 := fromScan routeOK 6432 5 (by decide +kernel)
private theorem checked6464 : span (fun i => routeOK i=true) 6464 5 := fromScan routeOK 6464 5 (by decide +kernel)
private theorem checked6496 : span (fun i => routeOK i=true) 6496 5 := fromScan routeOK 6496 5 (by decide +kernel)
private theorem checked6528 : span (fun i => routeOK i=true) 6528 5 := fromScan routeOK 6528 5 (by decide +kernel)
private theorem checked6560 : span (fun i => routeOK i=true) 6560 5 := fromScan routeOK 6560 5 (by decide +kernel)
private theorem checked6592 : span (fun i => routeOK i=true) 6592 5 := fromScan routeOK 6592 5 (by decide +kernel)
private theorem checked6624 : span (fun i => routeOK i=true) 6624 5 := fromScan routeOK 6624 5 (by decide +kernel)
private theorem checked6656 : span (fun i => routeOK i=true) 6656 5 := fromScan routeOK 6656 5 (by decide +kernel)
private theorem checked6688 : span (fun i => routeOK i=true) 6688 5 := fromScan routeOK 6688 5 (by decide +kernel)
private theorem checked6720 : span (fun i => routeOK i=true) 6720 5 := fromScan routeOK 6720 5 (by decide +kernel)
private theorem checked6752 : span (fun i => routeOK i=true) 6752 5 := fromScan routeOK 6752 5 (by decide +kernel)
private theorem checked6784 : span (fun i => routeOK i=true) 6784 5 := fromScan routeOK 6784 5 (by decide +kernel)
private theorem checked6816 : span (fun i => routeOK i=true) 6816 5 := fromScan routeOK 6816 5 (by decide +kernel)
private theorem checked6848 : span (fun i => routeOK i=true) 6848 5 := fromScan routeOK 6848 5 (by decide +kernel)
private theorem checked6880 : span (fun i => routeOK i=true) 6880 5 := fromScan routeOK 6880 5 (by decide +kernel)
private theorem checked6912 : span (fun i => routeOK i=true) 6912 5 := fromScan routeOK 6912 5 (by decide +kernel)
private theorem checked6944 : span (fun i => routeOK i=true) 6944 5 := fromScan routeOK 6944 5 (by decide +kernel)
private theorem checked6976 : span (fun i => routeOK i=true) 6976 5 := fromScan routeOK 6976 5 (by decide +kernel)
private theorem checked7008 : span (fun i => routeOK i=true) 7008 5 := fromScan routeOK 7008 5 (by decide +kernel)
private theorem checked7040 : span (fun i => routeOK i=true) 7040 5 := fromScan routeOK 7040 5 (by decide +kernel)
private theorem checked7072 : span (fun i => routeOK i=true) 7072 5 := fromScan routeOK 7072 5 (by decide +kernel)
private theorem checked7104 : span (fun i => routeOK i=true) 7104 5 := fromScan routeOK 7104 5 (by decide +kernel)
private theorem checked7136 : span (fun i => routeOK i=true) 7136 5 := fromScan routeOK 7136 5 (by decide +kernel)
private theorem checked7168 : span (fun i => routeOK i=true) 7168 5 := fromScan routeOK 7168 5 (by decide +kernel)
private theorem checked7200 : span (fun i => routeOK i=true) 7200 5 := fromScan routeOK 7200 5 (by decide +kernel)
private theorem checked7232 : span (fun i => routeOK i=true) 7232 5 := fromScan routeOK 7232 5 (by decide +kernel)
private theorem checked7264 : span (fun i => routeOK i=true) 7264 5 := fromScan routeOK 7264 5 (by decide +kernel)
private theorem checked7296 : span (fun i => routeOK i=true) 7296 5 := fromScan routeOK 7296 5 (by decide +kernel)
private theorem checked7328 : span (fun i => routeOK i=true) 7328 5 := fromScan routeOK 7328 5 (by decide +kernel)
private theorem checked7360 : span (fun i => routeOK i=true) 7360 5 := fromScan routeOK 7360 5 (by decide +kernel)
private theorem checked7392 : span (fun i => routeOK i=true) 7392 5 := fromScan routeOK 7392 5 (by decide +kernel)
private theorem checked7424 : span (fun i => routeOK i=true) 7424 5 := fromScan routeOK 7424 5 (by decide +kernel)
private theorem checked7456 : span (fun i => routeOK i=true) 7456 5 := fromScan routeOK 7456 5 (by decide +kernel)
private theorem checked7488 : span (fun i => routeOK i=true) 7488 5 := fromScan routeOK 7488 5 (by decide +kernel)
private theorem checked7520 : span (fun i => routeOK i=true) 7520 5 := fromScan routeOK 7520 5 (by decide +kernel)
private theorem checked7552 : span (fun i => routeOK i=true) 7552 5 := fromScan routeOK 7552 5 (by decide +kernel)
private theorem checked7584 : span (fun i => routeOK i=true) 7584 5 := fromScan routeOK 7584 5 (by decide +kernel)
private theorem checked7616 : span (fun i => routeOK i=true) 7616 5 := fromScan routeOK 7616 5 (by decide +kernel)
private theorem checked7648 : span (fun i => routeOK i=true) 7648 5 := fromScan routeOK 7648 5 (by decide +kernel)
private theorem checked7680 : span (fun i => routeOK i=true) 7680 5 := fromScan routeOK 7680 5 (by decide +kernel)
private theorem checked7712 : span (fun i => routeOK i=true) 7712 5 := fromScan routeOK 7712 5 (by decide +kernel)
private theorem checked7744 : span (fun i => routeOK i=true) 7744 5 := fromScan routeOK 7744 5 (by decide +kernel)
private theorem checked7776 : span (fun i => routeOK i=true) 7776 5 := fromScan routeOK 7776 5 (by decide +kernel)
private theorem checked7808 : span (fun i => routeOK i=true) 7808 5 := fromScan routeOK 7808 5 (by decide +kernel)
private theorem checked7840 : span (fun i => routeOK i=true) 7840 5 := fromScan routeOK 7840 5 (by decide +kernel)
private theorem checked7872 : span (fun i => routeOK i=true) 7872 5 := fromScan routeOK 7872 5 (by decide +kernel)
private theorem checked7904 : span (fun i => routeOK i=true) 7904 5 := fromScan routeOK 7904 5 (by decide +kernel)
private theorem checked7936 : span (fun i => routeOK i=true) 7936 5 := fromScan routeOK 7936 5 (by decide +kernel)
private theorem checked7968 : span (fun i => routeOK i=true) 7968 5 := fromScan routeOK 7968 5 (by decide +kernel)
private theorem checked8000 : span (fun i => routeOK i=true) 8000 5 := fromScan routeOK 8000 5 (by decide +kernel)
private theorem checked8032 : span (fun i => routeOK i=true) 8032 5 := fromScan routeOK 8032 5 (by decide +kernel)
private theorem checked8064 : span (fun i => routeOK i=true) 8064 5 := fromScan routeOK 8064 5 (by decide +kernel)
private theorem checked8096 : span (fun i => routeOK i=true) 8096 5 := fromScan routeOK 8096 5 (by decide +kernel)
private theorem checked8128 : span (fun i => routeOK i=true) 8128 5 := fromScan routeOK 8128 5 (by decide +kernel)
private theorem checked8160 : span (fun i => routeOK i=true) 8160 5 := fromScan routeOK 8160 5 (by decide +kernel)
private theorem checked8192 : span (fun i => routeOK i=true) 8192 5 := fromScan routeOK 8192 5 (by decide +kernel)
private theorem checked8224 : span (fun i => routeOK i=true) 8224 5 := fromScan routeOK 8224 5 (by decide +kernel)
private theorem checked8256 : span (fun i => routeOK i=true) 8256 5 := fromScan routeOK 8256 5 (by decide +kernel)
private theorem checked8288 : span (fun i => routeOK i=true) 8288 5 := fromScan routeOK 8288 5 (by decide +kernel)
private theorem checked8320 : span (fun i => routeOK i=true) 8320 5 := fromScan routeOK 8320 5 (by decide +kernel)
private theorem checked8352 : span (fun i => routeOK i=true) 8352 5 := fromScan routeOK 8352 5 (by decide +kernel)
private theorem checked8384 : span (fun i => routeOK i=true) 8384 5 := fromScan routeOK 8384 5 (by decide +kernel)
private theorem checked8416 : span (fun i => routeOK i=true) 8416 5 := fromScan routeOK 8416 5 (by decide +kernel)
private theorem checked8448 : span (fun i => routeOK i=true) 8448 5 := fromScan routeOK 8448 5 (by decide +kernel)
private theorem checked8480 : span (fun i => routeOK i=true) 8480 5 := fromScan routeOK 8480 5 (by decide +kernel)
private theorem checked8512 : span (fun i => routeOK i=true) 8512 5 := fromScan routeOK 8512 5 (by decide +kernel)
private theorem checked8544 : span (fun i => routeOK i=true) 8544 5 := fromScan routeOK 8544 5 (by decide +kernel)
private theorem checked8576 : span (fun i => routeOK i=true) 8576 5 := fromScan routeOK 8576 5 (by decide +kernel)
private theorem checked8608 : span (fun i => routeOK i=true) 8608 5 := fromScan routeOK 8608 5 (by decide +kernel)
private theorem checked8640 : span (fun i => routeOK i=true) 8640 5 := fromScan routeOK 8640 5 (by decide +kernel)
private theorem checked8672 : span (fun i => routeOK i=true) 8672 5 := fromScan routeOK 8672 5 (by decide +kernel)
private theorem checked8704 : span (fun i => routeOK i=true) 8704 5 := fromScan routeOK 8704 5 (by decide +kernel)
private theorem checked8736 : span (fun i => routeOK i=true) 8736 5 := fromScan routeOK 8736 5 (by decide +kernel)
private theorem checked8768 : span (fun i => routeOK i=true) 8768 5 := fromScan routeOK 8768 5 (by decide +kernel)
private theorem checked8800 : span (fun i => routeOK i=true) 8800 5 := fromScan routeOK 8800 5 (by decide +kernel)
private theorem checked8832 : span (fun i => routeOK i=true) 8832 5 := fromScan routeOK 8832 5 (by decide +kernel)
private theorem checked8864 : span (fun i => routeOK i=true) 8864 5 := fromScan routeOK 8864 5 (by decide +kernel)
private theorem checked8896 : span (fun i => routeOK i=true) 8896 5 := fromScan routeOK 8896 5 (by decide +kernel)
private theorem checked8928 : span (fun i => routeOK i=true) 8928 5 := fromScan routeOK 8928 5 (by decide +kernel)
private theorem checked8960 : span (fun i => routeOK i=true) 8960 5 := fromScan routeOK 8960 5 (by decide +kernel)
private theorem checked8992 : span (fun i => routeOK i=true) 8992 5 := fromScan routeOK 8992 5 (by decide +kernel)
private theorem checked9024 : span (fun i => routeOK i=true) 9024 5 := fromScan routeOK 9024 5 (by decide +kernel)
private theorem checked9056 : span (fun i => routeOK i=true) 9056 5 := fromScan routeOK 9056 5 (by decide +kernel)
private theorem checked9088 : span (fun i => routeOK i=true) 9088 5 := fromScan routeOK 9088 5 (by decide +kernel)
private theorem checked9120 : span (fun i => routeOK i=true) 9120 5 := fromScan routeOK 9120 5 (by decide +kernel)
private theorem checked9152 : span (fun i => routeOK i=true) 9152 5 := fromScan routeOK 9152 5 (by decide +kernel)
private theorem checked9184 : span (fun i => routeOK i=true) 9184 5 := fromScan routeOK 9184 5 (by decide +kernel)
private theorem checked9216 : span (fun i => routeOK i=true) 9216 5 := fromScan routeOK 9216 5 (by decide +kernel)
private theorem checked9248 : span (fun i => routeOK i=true) 9248 5 := fromScan routeOK 9248 5 (by decide +kernel)
private theorem checked9280 : span (fun i => routeOK i=true) 9280 5 := fromScan routeOK 9280 5 (by decide +kernel)
private theorem checked9312 : span (fun i => routeOK i=true) 9312 5 := fromScan routeOK 9312 5 (by decide +kernel)
private theorem checked9344 : span (fun i => routeOK i=true) 9344 5 := fromScan routeOK 9344 5 (by decide +kernel)
private theorem checked9376 : span (fun i => routeOK i=true) 9376 5 := fromScan routeOK 9376 5 (by decide +kernel)
private theorem checked9408 : span (fun i => routeOK i=true) 9408 5 := fromScan routeOK 9408 5 (by decide +kernel)
private theorem checked9440 : span (fun i => routeOK i=true) 9440 5 := fromScan routeOK 9440 5 (by decide +kernel)
private theorem checked9472 : span (fun i => routeOK i=true) 9472 5 := fromScan routeOK 9472 5 (by decide +kernel)
private theorem checked9504 : span (fun i => routeOK i=true) 9504 5 := fromScan routeOK 9504 5 (by decide +kernel)
private theorem checked9536 : span (fun i => routeOK i=true) 9536 5 := fromScan routeOK 9536 5 (by decide +kernel)
private theorem checked9568 : span (fun i => routeOK i=true) 9568 5 := fromScan routeOK 9568 5 (by decide +kernel)
private theorem checked9600 : span (fun i => routeOK i=true) 9600 5 := fromScan routeOK 9600 5 (by decide +kernel)
private theorem checked9632 : span (fun i => routeOK i=true) 9632 5 := fromScan routeOK 9632 5 (by decide +kernel)
private theorem checked9664 : span (fun i => routeOK i=true) 9664 5 := fromScan routeOK 9664 5 (by decide +kernel)
private theorem checked9696 : span (fun i => routeOK i=true) 9696 5 := fromScan routeOK 9696 5 (by decide +kernel)
private theorem checked9728 : span (fun i => routeOK i=true) 9728 5 := fromScan routeOK 9728 5 (by decide +kernel)
private theorem checked9760 : span (fun i => routeOK i=true) 9760 5 := fromScan routeOK 9760 5 (by decide +kernel)
private theorem checked9792 : span (fun i => routeOK i=true) 9792 5 := fromScan routeOK 9792 5 (by decide +kernel)
private theorem checked9824 : span (fun i => routeOK i=true) 9824 5 := fromScan routeOK 9824 5 (by decide +kernel)
private theorem checked9856 : span (fun i => routeOK i=true) 9856 5 := fromScan routeOK 9856 5 (by decide +kernel)
private theorem checked9888 : span (fun i => routeOK i=true) 9888 5 := fromScan routeOK 9888 5 (by decide +kernel)
private theorem checked9920 : span (fun i => routeOK i=true) 9920 5 := fromScan routeOK 9920 5 (by decide +kernel)
private theorem checked9952 : span (fun i => routeOK i=true) 9952 5 := fromScan routeOK 9952 5 (by decide +kernel)
private theorem checked9984 : span (fun i => routeOK i=true) 9984 5 := fromScan routeOK 9984 5 (by decide +kernel)
private theorem checked10016 : span (fun i => routeOK i=true) 10016 5 := fromScan routeOK 10016 5 (by decide +kernel)
private theorem checked10048 : span (fun i => routeOK i=true) 10048 5 := fromScan routeOK 10048 5 (by decide +kernel)
private theorem checked10080 : span (fun i => routeOK i=true) 10080 5 := fromScan routeOK 10080 5 (by decide +kernel)
private theorem checked10112 : span (fun i => routeOK i=true) 10112 5 := fromScan routeOK 10112 5 (by decide +kernel)
private theorem checked10144 : span (fun i => routeOK i=true) 10144 5 := fromScan routeOK 10144 5 (by decide +kernel)
private theorem checked10176 : span (fun i => routeOK i=true) 10176 5 := fromScan routeOK 10176 5 (by decide +kernel)
private theorem checked10208 : span (fun i => routeOK i=true) 10208 5 := fromScan routeOK 10208 5 (by decide +kernel)
private theorem checked10240 : span (fun i => routeOK i=true) 10240 5 := fromScan routeOK 10240 5 (by decide +kernel)
private theorem checked10272 : span (fun i => routeOK i=true) 10272 5 := fromScan routeOK 10272 5 (by decide +kernel)
private theorem checked10304 : span (fun i => routeOK i=true) 10304 5 := fromScan routeOK 10304 5 (by decide +kernel)
private theorem checked10336 : span (fun i => routeOK i=true) 10336 5 := fromScan routeOK 10336 5 (by decide +kernel)
private theorem checked10368 : span (fun i => routeOK i=true) 10368 5 := fromScan routeOK 10368 5 (by decide +kernel)
private theorem checked10400 : span (fun i => routeOK i=true) 10400 5 := fromScan routeOK 10400 5 (by decide +kernel)
private theorem checked10432 : span (fun i => routeOK i=true) 10432 5 := fromScan routeOK 10432 5 (by decide +kernel)
private theorem checked10464 : span (fun i => routeOK i=true) 10464 5 := fromScan routeOK 10464 5 (by decide +kernel)
private theorem checked10496 : span (fun i => routeOK i=true) 10496 5 := fromScan routeOK 10496 5 (by decide +kernel)
private theorem checked10528 : span (fun i => routeOK i=true) 10528 5 := fromScan routeOK 10528 5 (by decide +kernel)
private theorem checked10560 : span (fun i => routeOK i=true) 10560 5 := fromScan routeOK 10560 5 (by decide +kernel)
private theorem checked10592 : span (fun i => routeOK i=true) 10592 5 := fromScan routeOK 10592 5 (by decide +kernel)
private theorem checked10624 : span (fun i => routeOK i=true) 10624 5 := fromScan routeOK 10624 5 (by decide +kernel)
private theorem checked10656 : span (fun i => routeOK i=true) 10656 5 := fromScan routeOK 10656 5 (by decide +kernel)
private theorem checked10688 : span (fun i => routeOK i=true) 10688 5 := fromScan routeOK 10688 5 (by decide +kernel)
private theorem checked10720 : span (fun i => routeOK i=true) 10720 5 := fromScan routeOK 10720 5 (by decide +kernel)
private theorem checked10752 : span (fun i => routeOK i=true) 10752 5 := fromScan routeOK 10752 5 (by decide +kernel)
private theorem checked10784 : span (fun i => routeOK i=true) 10784 5 := fromScan routeOK 10784 5 (by decide +kernel)
private theorem checked10816 : span (fun i => routeOK i=true) 10816 5 := fromScan routeOK 10816 5 (by decide +kernel)
private theorem checked10848 : span (fun i => routeOK i=true) 10848 5 := fromScan routeOK 10848 5 (by decide +kernel)
private theorem checked10880 : span (fun i => routeOK i=true) 10880 5 := fromScan routeOK 10880 5 (by decide +kernel)
private theorem checked10912 : span (fun i => routeOK i=true) 10912 5 := fromScan routeOK 10912 5 (by decide +kernel)
private theorem checked10944 : span (fun i => routeOK i=true) 10944 5 := fromScan routeOK 10944 5 (by decide +kernel)
private theorem checked10976 : span (fun i => routeOK i=true) 10976 5 := fromScan routeOK 10976 5 (by decide +kernel)
private theorem checked11008 : span (fun i => routeOK i=true) 11008 5 := fromScan routeOK 11008 5 (by decide +kernel)
private theorem checked11040 : span (fun i => routeOK i=true) 11040 5 := fromScan routeOK 11040 5 (by decide +kernel)
private theorem checked11072 : span (fun i => routeOK i=true) 11072 5 := fromScan routeOK 11072 5 (by decide +kernel)
private theorem checked11104 : span (fun i => routeOK i=true) 11104 5 := fromScan routeOK 11104 5 (by decide +kernel)
private theorem checked11136 : span (fun i => routeOK i=true) 11136 5 := fromScan routeOK 11136 5 (by decide +kernel)
private theorem checked11168 : span (fun i => routeOK i=true) 11168 5 := fromScan routeOK 11168 5 (by decide +kernel)
private theorem checked11200 : span (fun i => routeOK i=true) 11200 5 := fromScan routeOK 11200 5 (by decide +kernel)
private theorem checked11232 : span (fun i => routeOK i=true) 11232 5 := fromScan routeOK 11232 5 (by decide +kernel)
private theorem checked11264 : span (fun i => routeOK i=true) 11264 5 := fromScan routeOK 11264 5 (by decide +kernel)
private theorem checked11296 : span (fun i => routeOK i=true) 11296 5 := fromScan routeOK 11296 5 (by decide +kernel)
private theorem checked11328 : span (fun i => routeOK i=true) 11328 5 := fromScan routeOK 11328 5 (by decide +kernel)
private theorem checked11360 : span (fun i => routeOK i=true) 11360 5 := fromScan routeOK 11360 5 (by decide +kernel)
private theorem checked11392 : span (fun i => routeOK i=true) 11392 5 := fromScan routeOK 11392 5 (by decide +kernel)
private theorem checked11424 : span (fun i => routeOK i=true) 11424 5 := fromScan routeOK 11424 5 (by decide +kernel)
private theorem checked11456 : span (fun i => routeOK i=true) 11456 5 := fromScan routeOK 11456 5 (by decide +kernel)
private theorem checked11488 : span (fun i => routeOK i=true) 11488 5 := fromScan routeOK 11488 5 (by decide +kernel)
private theorem checked11520 : span (fun i => routeOK i=true) 11520 5 := fromScan routeOK 11520 5 (by decide +kernel)
private theorem checked11552 : span (fun i => routeOK i=true) 11552 5 := fromScan routeOK 11552 5 (by decide +kernel)
private theorem checked11584 : span (fun i => routeOK i=true) 11584 5 := fromScan routeOK 11584 5 (by decide +kernel)
private theorem checked11616 : span (fun i => routeOK i=true) 11616 5 := fromScan routeOK 11616 5 (by decide +kernel)
private theorem checked11648 : span (fun i => routeOK i=true) 11648 5 := fromScan routeOK 11648 5 (by decide +kernel)
private theorem checked11680 : span (fun i => routeOK i=true) 11680 5 := fromScan routeOK 11680 5 (by decide +kernel)
private theorem checked11712 : span (fun i => routeOK i=true) 11712 5 := fromScan routeOK 11712 5 (by decide +kernel)
private theorem checked11744 : span (fun i => routeOK i=true) 11744 5 := fromScan routeOK 11744 5 (by decide +kernel)
private theorem checked11776 : span (fun i => routeOK i=true) 11776 5 := fromScan routeOK 11776 5 (by decide +kernel)
private theorem checked11808 : span (fun i => routeOK i=true) 11808 5 := fromScan routeOK 11808 5 (by decide +kernel)
private theorem checked11840 : span (fun i => routeOK i=true) 11840 5 := fromScan routeOK 11840 5 (by decide +kernel)
private theorem checked11872 : span (fun i => routeOK i=true) 11872 5 := fromScan routeOK 11872 5 (by decide +kernel)
private theorem checked11904 : span (fun i => routeOK i=true) 11904 5 := fromScan routeOK 11904 5 (by decide +kernel)
private theorem checked11936 : span (fun i => routeOK i=true) 11936 5 := fromScan routeOK 11936 5 (by decide +kernel)
private theorem checked11968 : span (fun i => routeOK i=true) 11968 5 := fromScan routeOK 11968 5 (by decide +kernel)
private theorem checked12000 : span (fun i => routeOK i=true) 12000 5 := fromScan routeOK 12000 5 (by decide +kernel)
private theorem checked12032 : span (fun i => routeOK i=true) 12032 5 := fromScan routeOK 12032 5 (by decide +kernel)
private theorem checked12064 : span (fun i => routeOK i=true) 12064 5 := fromScan routeOK 12064 5 (by decide +kernel)
private theorem checked12096 : span (fun i => routeOK i=true) 12096 5 := fromScan routeOK 12096 5 (by decide +kernel)
private theorem checked12128 : span (fun i => routeOK i=true) 12128 5 := fromScan routeOK 12128 5 (by decide +kernel)
private theorem checked12160 : span (fun i => routeOK i=true) 12160 5 := fromScan routeOK 12160 5 (by decide +kernel)
private theorem checked12192 : span (fun i => routeOK i=true) 12192 5 := fromScan routeOK 12192 5 (by decide +kernel)
private theorem checked12224 : span (fun i => routeOK i=true) 12224 5 := fromScan routeOK 12224 5 (by decide +kernel)
private theorem checked12256 : span (fun i => routeOK i=true) 12256 5 := fromScan routeOK 12256 5 (by decide +kernel)
private theorem checked12288 : span (fun i => routeOK i=true) 12288 5 := fromScan routeOK 12288 5 (by decide +kernel)
private theorem checked12320 : span (fun i => routeOK i=true) 12320 5 := fromScan routeOK 12320 5 (by decide +kernel)
private theorem checked12352 : span (fun i => routeOK i=true) 12352 5 := fromScan routeOK 12352 5 (by decide +kernel)
private theorem checked12384 : span (fun i => routeOK i=true) 12384 5 := fromScan routeOK 12384 5 (by decide +kernel)
private theorem checked12416 : span (fun i => routeOK i=true) 12416 5 := fromScan routeOK 12416 5 (by decide +kernel)
private theorem checked12448 : span (fun i => routeOK i=true) 12448 5 := fromScan routeOK 12448 5 (by decide +kernel)
private theorem checked12480 : span (fun i => routeOK i=true) 12480 5 := fromScan routeOK 12480 5 (by decide +kernel)
private theorem checked12512 : span (fun i => routeOK i=true) 12512 5 := fromScan routeOK 12512 5 (by decide +kernel)
private theorem checked12544 : span (fun i => routeOK i=true) 12544 5 := fromScan routeOK 12544 5 (by decide +kernel)
private theorem checked12576 : span (fun i => routeOK i=true) 12576 5 := fromScan routeOK 12576 5 (by decide +kernel)
private theorem checked12608 : span (fun i => routeOK i=true) 12608 5 := fromScan routeOK 12608 5 (by decide +kernel)
private theorem checked12640 : span (fun i => routeOK i=true) 12640 5 := fromScan routeOK 12640 5 (by decide +kernel)
private theorem checked12672 : span (fun i => routeOK i=true) 12672 5 := fromScan routeOK 12672 5 (by decide +kernel)
private theorem checked12704 : span (fun i => routeOK i=true) 12704 5 := fromScan routeOK 12704 5 (by decide +kernel)
private theorem checked12736 : span (fun i => routeOK i=true) 12736 5 := fromScan routeOK 12736 5 (by decide +kernel)
private theorem checked12768 : span (fun i => routeOK i=true) 12768 5 := fromScan routeOK 12768 5 (by decide +kernel)
private theorem checked12800 : span (fun i => routeOK i=true) 12800 5 := fromScan routeOK 12800 5 (by decide +kernel)
private theorem checked12832 : span (fun i => routeOK i=true) 12832 5 := fromScan routeOK 12832 5 (by decide +kernel)
private theorem checked12864 : span (fun i => routeOK i=true) 12864 5 := fromScan routeOK 12864 5 (by decide +kernel)
private theorem checked12896 : span (fun i => routeOK i=true) 12896 5 := fromScan routeOK 12896 5 (by decide +kernel)
private theorem checked12928 : span (fun i => routeOK i=true) 12928 5 := fromScan routeOK 12928 5 (by decide +kernel)
private theorem checked12960 : span (fun i => routeOK i=true) 12960 5 := fromScan routeOK 12960 5 (by decide +kernel)
private theorem checked12992 : span (fun i => routeOK i=true) 12992 5 := fromScan routeOK 12992 5 (by decide +kernel)
private theorem checked13024 : span (fun i => routeOK i=true) 13024 5 := fromScan routeOK 13024 5 (by decide +kernel)
private theorem checked13056 : span (fun i => routeOK i=true) 13056 5 := fromScan routeOK 13056 5 (by decide +kernel)
private theorem checked13088 : span (fun i => routeOK i=true) 13088 5 := fromScan routeOK 13088 5 (by decide +kernel)
private theorem checked13120 : span (fun i => routeOK i=true) 13120 5 := fromScan routeOK 13120 5 (by decide +kernel)
private theorem checked13152 : span (fun i => routeOK i=true) 13152 5 := fromScan routeOK 13152 5 (by decide +kernel)
private theorem checked13184 : span (fun i => routeOK i=true) 13184 5 := fromScan routeOK 13184 5 (by decide +kernel)
private theorem checked13216 : span (fun i => routeOK i=true) 13216 5 := fromScan routeOK 13216 5 (by decide +kernel)
private theorem checked13248 : span (fun i => routeOK i=true) 13248 5 := fromScan routeOK 13248 5 (by decide +kernel)
private theorem checked13280 : span (fun i => routeOK i=true) 13280 5 := fromScan routeOK 13280 5 (by decide +kernel)
private theorem checked13312 : span (fun i => routeOK i=true) 13312 5 := fromScan routeOK 13312 5 (by decide +kernel)
private theorem checked13344 : span (fun i => routeOK i=true) 13344 5 := fromScan routeOK 13344 5 (by decide +kernel)
private theorem checked13376 : span (fun i => routeOK i=true) 13376 5 := fromScan routeOK 13376 5 (by decide +kernel)
private theorem checked13408 : span (fun i => routeOK i=true) 13408 5 := fromScan routeOK 13408 5 (by decide +kernel)
private theorem checked13440 : span (fun i => routeOK i=true) 13440 5 := fromScan routeOK 13440 5 (by decide +kernel)
private theorem checked13472 : span (fun i => routeOK i=true) 13472 5 := fromScan routeOK 13472 5 (by decide +kernel)
private theorem checked13504 : span (fun i => routeOK i=true) 13504 5 := fromScan routeOK 13504 5 (by decide +kernel)
private theorem checked13536 : span (fun i => routeOK i=true) 13536 5 := fromScan routeOK 13536 5 (by decide +kernel)
private theorem checked13568 : span (fun i => routeOK i=true) 13568 5 := fromScan routeOK 13568 5 (by decide +kernel)
private theorem checked13600 : span (fun i => routeOK i=true) 13600 5 := fromScan routeOK 13600 5 (by decide +kernel)
private theorem checked13632 : span (fun i => routeOK i=true) 13632 5 := fromScan routeOK 13632 5 (by decide +kernel)
private theorem checked13664 : span (fun i => routeOK i=true) 13664 5 := fromScan routeOK 13664 5 (by decide +kernel)
private theorem checked13696 : span (fun i => routeOK i=true) 13696 5 := fromScan routeOK 13696 5 (by decide +kernel)
private theorem checked13728 : span (fun i => routeOK i=true) 13728 5 := fromScan routeOK 13728 5 (by decide +kernel)
private theorem checked13760 : span (fun i => routeOK i=true) 13760 5 := fromScan routeOK 13760 5 (by decide +kernel)
private theorem checked13792 : span (fun i => routeOK i=true) 13792 5 := fromScan routeOK 13792 5 (by decide +kernel)
private theorem checked13824 : span (fun i => routeOK i=true) 13824 5 := fromScan routeOK 13824 5 (by decide +kernel)
private theorem checked13856 : span (fun i => routeOK i=true) 13856 5 := fromScan routeOK 13856 5 (by decide +kernel)
private theorem checked13888 : span (fun i => routeOK i=true) 13888 5 := fromScan routeOK 13888 5 (by decide +kernel)
private theorem checked13920 : span (fun i => routeOK i=true) 13920 5 := fromScan routeOK 13920 5 (by decide +kernel)
private theorem checked13952 : span (fun i => routeOK i=true) 13952 5 := fromScan routeOK 13952 5 (by decide +kernel)
private theorem checked13984 : span (fun i => routeOK i=true) 13984 5 := fromScan routeOK 13984 5 (by decide +kernel)
private theorem checked14016 : span (fun i => routeOK i=true) 14016 5 := fromScan routeOK 14016 5 (by decide +kernel)
private theorem checked14048 : span (fun i => routeOK i=true) 14048 5 := fromScan routeOK 14048 5 (by decide +kernel)
private theorem checked14080 : span (fun i => routeOK i=true) 14080 5 := fromScan routeOK 14080 5 (by decide +kernel)
private theorem checked14112 : span (fun i => routeOK i=true) 14112 5 := fromScan routeOK 14112 5 (by decide +kernel)
private theorem checked14144 : span (fun i => routeOK i=true) 14144 5 := fromScan routeOK 14144 5 (by decide +kernel)
private theorem checked14176 : span (fun i => routeOK i=true) 14176 5 := fromScan routeOK 14176 5 (by decide +kernel)
private theorem checked14208 : span (fun i => routeOK i=true) 14208 5 := fromScan routeOK 14208 5 (by decide +kernel)
private theorem checked14240 : span (fun i => routeOK i=true) 14240 5 := fromScan routeOK 14240 5 (by decide +kernel)
private theorem checked14272 : span (fun i => routeOK i=true) 14272 5 := fromScan routeOK 14272 5 (by decide +kernel)
private theorem checked14304 : span (fun i => routeOK i=true) 14304 5 := fromScan routeOK 14304 5 (by decide +kernel)
private theorem checked14336 : span (fun i => routeOK i=true) 14336 5 := fromScan routeOK 14336 5 (by decide +kernel)
private theorem checked14368 : span (fun i => routeOK i=true) 14368 5 := fromScan routeOK 14368 5 (by decide +kernel)
private theorem checked14400 : span (fun i => routeOK i=true) 14400 5 := fromScan routeOK 14400 5 (by decide +kernel)
private theorem checked14432 : span (fun i => routeOK i=true) 14432 5 := fromScan routeOK 14432 5 (by decide +kernel)
private theorem checked14464 : span (fun i => routeOK i=true) 14464 5 := fromScan routeOK 14464 5 (by decide +kernel)
private theorem checked14496 : span (fun i => routeOK i=true) 14496 5 := fromScan routeOK 14496 5 (by decide +kernel)
private theorem checked14528 : span (fun i => routeOK i=true) 14528 5 := fromScan routeOK 14528 5 (by decide +kernel)
private theorem checked14560 : span (fun i => routeOK i=true) 14560 5 := fromScan routeOK 14560 5 (by decide +kernel)
private theorem checked14592 : span (fun i => routeOK i=true) 14592 5 := fromScan routeOK 14592 5 (by decide +kernel)
private theorem checked14624 : span (fun i => routeOK i=true) 14624 5 := fromScan routeOK 14624 5 (by decide +kernel)
private theorem checked14656 : span (fun i => routeOK i=true) 14656 5 := fromScan routeOK 14656 5 (by decide +kernel)
private theorem checked14688 : span (fun i => routeOK i=true) 14688 5 := fromScan routeOK 14688 5 (by decide +kernel)
private theorem checked14720 : span (fun i => routeOK i=true) 14720 5 := fromScan routeOK 14720 5 (by decide +kernel)
private theorem checked14752 : span (fun i => routeOK i=true) 14752 5 := fromScan routeOK 14752 5 (by decide +kernel)
private theorem checked14784 : span (fun i => routeOK i=true) 14784 5 := fromScan routeOK 14784 5 (by decide +kernel)
private theorem checked14816 : span (fun i => routeOK i=true) 14816 5 := fromScan routeOK 14816 5 (by decide +kernel)
private theorem checked14848 : span (fun i => routeOK i=true) 14848 5 := fromScan routeOK 14848 5 (by decide +kernel)
private theorem checked14880 : span (fun i => routeOK i=true) 14880 5 := fromScan routeOK 14880 5 (by decide +kernel)
private theorem checked14912 : span (fun i => routeOK i=true) 14912 5 := fromScan routeOK 14912 5 (by decide +kernel)
private theorem checked14944 : span (fun i => routeOK i=true) 14944 5 := fromScan routeOK 14944 5 (by decide +kernel)
private theorem checked14976 : span (fun i => routeOK i=true) 14976 5 := fromScan routeOK 14976 5 (by decide +kernel)
private theorem checked15008 : span (fun i => routeOK i=true) 15008 5 := fromScan routeOK 15008 5 (by decide +kernel)
private theorem checked15040 : span (fun i => routeOK i=true) 15040 5 := fromScan routeOK 15040 5 (by decide +kernel)
private theorem checked15072 : span (fun i => routeOK i=true) 15072 5 := fromScan routeOK 15072 5 (by decide +kernel)
private theorem checked15104 : span (fun i => routeOK i=true) 15104 5 := fromScan routeOK 15104 5 (by decide +kernel)
private theorem checked15136 : span (fun i => routeOK i=true) 15136 5 := fromScan routeOK 15136 5 (by decide +kernel)
private theorem checked15168 : span (fun i => routeOK i=true) 15168 5 := fromScan routeOK 15168 5 (by decide +kernel)
private theorem checked15200 : span (fun i => routeOK i=true) 15200 5 := fromScan routeOK 15200 5 (by decide +kernel)
private theorem checked15232 : span (fun i => routeOK i=true) 15232 5 := fromScan routeOK 15232 5 (by decide +kernel)
private theorem checked15264 : span (fun i => routeOK i=true) 15264 5 := fromScan routeOK 15264 5 (by decide +kernel)
private theorem checked15296 : span (fun i => routeOK i=true) 15296 5 := fromScan routeOK 15296 5 (by decide +kernel)
private theorem checked15328 : span (fun i => routeOK i=true) 15328 5 := fromScan routeOK 15328 5 (by decide +kernel)
private theorem checked15360 : span (fun i => routeOK i=true) 15360 5 := fromScan routeOK 15360 5 (by decide +kernel)
private theorem checked15392 : span (fun i => routeOK i=true) 15392 5 := fromScan routeOK 15392 5 (by decide +kernel)
private theorem checked15424 : span (fun i => routeOK i=true) 15424 5 := fromScan routeOK 15424 5 (by decide +kernel)
private theorem checked15456 : span (fun i => routeOK i=true) 15456 5 := fromScan routeOK 15456 5 (by decide +kernel)
private theorem checked15488 : span (fun i => routeOK i=true) 15488 5 := fromScan routeOK 15488 5 (by decide +kernel)
private theorem checked15520 : span (fun i => routeOK i=true) 15520 5 := fromScan routeOK 15520 5 (by decide +kernel)
private theorem checked15552 : span (fun i => routeOK i=true) 15552 5 := fromScan routeOK 15552 5 (by decide +kernel)
private theorem checked15584 : span (fun i => routeOK i=true) 15584 5 := fromScan routeOK 15584 5 (by decide +kernel)
private theorem checked15616 : span (fun i => routeOK i=true) 15616 5 := fromScan routeOK 15616 5 (by decide +kernel)
private theorem checked15648 : span (fun i => routeOK i=true) 15648 5 := fromScan routeOK 15648 5 (by decide +kernel)
private theorem checked15680 : span (fun i => routeOK i=true) 15680 5 := fromScan routeOK 15680 5 (by decide +kernel)
private theorem checked15712 : span (fun i => routeOK i=true) 15712 5 := fromScan routeOK 15712 5 (by decide +kernel)
private theorem checked15744 : span (fun i => routeOK i=true) 15744 5 := fromScan routeOK 15744 5 (by decide +kernel)
private theorem checked15776 : span (fun i => routeOK i=true) 15776 5 := fromScan routeOK 15776 5 (by decide +kernel)
private theorem checked15808 : span (fun i => routeOK i=true) 15808 5 := fromScan routeOK 15808 5 (by decide +kernel)
private theorem checked15840 : span (fun i => routeOK i=true) 15840 5 := fromScan routeOK 15840 5 (by decide +kernel)
private theorem checked15872 : span (fun i => routeOK i=true) 15872 5 := fromScan routeOK 15872 5 (by decide +kernel)
private theorem checked15904 : span (fun i => routeOK i=true) 15904 5 := fromScan routeOK 15904 5 (by decide +kernel)
private theorem checked15936 : span (fun i => routeOK i=true) 15936 5 := fromScan routeOK 15936 5 (by decide +kernel)
private theorem checked15968 : span (fun i => routeOK i=true) 15968 5 := fromScan routeOK 15968 5 (by decide +kernel)
private theorem checked16000 : span (fun i => routeOK i=true) 16000 5 := fromScan routeOK 16000 5 (by decide +kernel)
private theorem checked16032 : span (fun i => routeOK i=true) 16032 5 := fromScan routeOK 16032 5 (by decide +kernel)
private theorem checked16064 : span (fun i => routeOK i=true) 16064 5 := fromScan routeOK 16064 5 (by decide +kernel)
private theorem checked16096 : span (fun i => routeOK i=true) 16096 5 := fromScan routeOK 16096 5 (by decide +kernel)
private theorem checked16128 : span (fun i => routeOK i=true) 16128 5 := fromScan routeOK 16128 5 (by decide +kernel)
private theorem checked16160 : span (fun i => routeOK i=true) 16160 5 := fromScan routeOK 16160 5 (by decide +kernel)
private theorem checked16192 : span (fun i => routeOK i=true) 16192 5 := fromScan routeOK 16192 5 (by decide +kernel)
private theorem checked16224 : span (fun i => routeOK i=true) 16224 5 := fromScan routeOK 16224 5 (by decide +kernel)
private theorem checked16256 : span (fun i => routeOK i=true) 16256 5 := fromScan routeOK 16256 5 (by decide +kernel)
private theorem checked16288 : span (fun i => routeOK i=true) 16288 5 := fromScan routeOK 16288 5 (by decide +kernel)
private theorem checked16320 : span (fun i => routeOK i=true) 16320 5 := fromScan routeOK 16320 5 (by decide +kernel)
private theorem checked16352 : span (fun i => routeOK i=true) 16352 5 := fromScan routeOK 16352 5 (by decide +kernel)
private theorem allChecked : span (fun i => routeOK i=true) 0 14 := ⟨⟨⟨⟨⟨⟨⟨⟨⟨checked0,checked32⟩,⟨checked64,checked96⟩⟩,⟨⟨checked128,checked160⟩,⟨checked192,checked224⟩⟩⟩,⟨⟨⟨checked256,checked288⟩,⟨checked320,checked352⟩⟩,⟨⟨checked384,checked416⟩,⟨checked448,checked480⟩⟩⟩⟩,⟨⟨⟨⟨checked512,checked544⟩,⟨checked576,checked608⟩⟩,⟨⟨checked640,checked672⟩,⟨checked704,checked736⟩⟩⟩,⟨⟨⟨checked768,checked800⟩,⟨checked832,checked864⟩⟩,⟨⟨checked896,checked928⟩,⟨checked960,checked992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked1024,checked1056⟩,⟨checked1088,checked1120⟩⟩,⟨⟨checked1152,checked1184⟩,⟨checked1216,checked1248⟩⟩⟩,⟨⟨⟨checked1280,checked1312⟩,⟨checked1344,checked1376⟩⟩,⟨⟨checked1408,checked1440⟩,⟨checked1472,checked1504⟩⟩⟩⟩,⟨⟨⟨⟨checked1536,checked1568⟩,⟨checked1600,checked1632⟩⟩,⟨⟨checked1664,checked1696⟩,⟨checked1728,checked1760⟩⟩⟩,⟨⟨⟨checked1792,checked1824⟩,⟨checked1856,checked1888⟩⟩,⟨⟨checked1920,checked1952⟩,⟨checked1984,checked2016⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨checked2048,checked2080⟩,⟨checked2112,checked2144⟩⟩,⟨⟨checked2176,checked2208⟩,⟨checked2240,checked2272⟩⟩⟩,⟨⟨⟨checked2304,checked2336⟩,⟨checked2368,checked2400⟩⟩,⟨⟨checked2432,checked2464⟩,⟨checked2496,checked2528⟩⟩⟩⟩,⟨⟨⟨⟨checked2560,checked2592⟩,⟨checked2624,checked2656⟩⟩,⟨⟨checked2688,checked2720⟩,⟨checked2752,checked2784⟩⟩⟩,⟨⟨⟨checked2816,checked2848⟩,⟨checked2880,checked2912⟩⟩,⟨⟨checked2944,checked2976⟩,⟨checked3008,checked3040⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked3072,checked3104⟩,⟨checked3136,checked3168⟩⟩,⟨⟨checked3200,checked3232⟩,⟨checked3264,checked3296⟩⟩⟩,⟨⟨⟨checked3328,checked3360⟩,⟨checked3392,checked3424⟩⟩,⟨⟨checked3456,checked3488⟩,⟨checked3520,checked3552⟩⟩⟩⟩,⟨⟨⟨⟨checked3584,checked3616⟩,⟨checked3648,checked3680⟩⟩,⟨⟨checked3712,checked3744⟩,⟨checked3776,checked3808⟩⟩⟩,⟨⟨⟨checked3840,checked3872⟩,⟨checked3904,checked3936⟩⟩,⟨⟨checked3968,checked4000⟩,⟨checked4032,checked4064⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨checked4096,checked4128⟩,⟨checked4160,checked4192⟩⟩,⟨⟨checked4224,checked4256⟩,⟨checked4288,checked4320⟩⟩⟩,⟨⟨⟨checked4352,checked4384⟩,⟨checked4416,checked4448⟩⟩,⟨⟨checked4480,checked4512⟩,⟨checked4544,checked4576⟩⟩⟩⟩,⟨⟨⟨⟨checked4608,checked4640⟩,⟨checked4672,checked4704⟩⟩,⟨⟨checked4736,checked4768⟩,⟨checked4800,checked4832⟩⟩⟩,⟨⟨⟨checked4864,checked4896⟩,⟨checked4928,checked4960⟩⟩,⟨⟨checked4992,checked5024⟩,⟨checked5056,checked5088⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked5120,checked5152⟩,⟨checked5184,checked5216⟩⟩,⟨⟨checked5248,checked5280⟩,⟨checked5312,checked5344⟩⟩⟩,⟨⟨⟨checked5376,checked5408⟩,⟨checked5440,checked5472⟩⟩,⟨⟨checked5504,checked5536⟩,⟨checked5568,checked5600⟩⟩⟩⟩,⟨⟨⟨⟨checked5632,checked5664⟩,⟨checked5696,checked5728⟩⟩,⟨⟨checked5760,checked5792⟩,⟨checked5824,checked5856⟩⟩⟩,⟨⟨⟨checked5888,checked5920⟩,⟨checked5952,checked5984⟩⟩,⟨⟨checked6016,checked6048⟩,⟨checked6080,checked6112⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨checked6144,checked6176⟩,⟨checked6208,checked6240⟩⟩,⟨⟨checked6272,checked6304⟩,⟨checked6336,checked6368⟩⟩⟩,⟨⟨⟨checked6400,checked6432⟩,⟨checked6464,checked6496⟩⟩,⟨⟨checked6528,checked6560⟩,⟨checked6592,checked6624⟩⟩⟩⟩,⟨⟨⟨⟨checked6656,checked6688⟩,⟨checked6720,checked6752⟩⟩,⟨⟨checked6784,checked6816⟩,⟨checked6848,checked6880⟩⟩⟩,⟨⟨⟨checked6912,checked6944⟩,⟨checked6976,checked7008⟩⟩,⟨⟨checked7040,checked7072⟩,⟨checked7104,checked7136⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked7168,checked7200⟩,⟨checked7232,checked7264⟩⟩,⟨⟨checked7296,checked7328⟩,⟨checked7360,checked7392⟩⟩⟩,⟨⟨⟨checked7424,checked7456⟩,⟨checked7488,checked7520⟩⟩,⟨⟨checked7552,checked7584⟩,⟨checked7616,checked7648⟩⟩⟩⟩,⟨⟨⟨⟨checked7680,checked7712⟩,⟨checked7744,checked7776⟩⟩,⟨⟨checked7808,checked7840⟩,⟨checked7872,checked7904⟩⟩⟩,⟨⟨⟨checked7936,checked7968⟩,⟨checked8000,checked8032⟩⟩,⟨⟨checked8064,checked8096⟩,⟨checked8128,checked8160⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨checked8192,checked8224⟩,⟨checked8256,checked8288⟩⟩,⟨⟨checked8320,checked8352⟩,⟨checked8384,checked8416⟩⟩⟩,⟨⟨⟨checked8448,checked8480⟩,⟨checked8512,checked8544⟩⟩,⟨⟨checked8576,checked8608⟩,⟨checked8640,checked8672⟩⟩⟩⟩,⟨⟨⟨⟨checked8704,checked8736⟩,⟨checked8768,checked8800⟩⟩,⟨⟨checked8832,checked8864⟩,⟨checked8896,checked8928⟩⟩⟩,⟨⟨⟨checked8960,checked8992⟩,⟨checked9024,checked9056⟩⟩,⟨⟨checked9088,checked9120⟩,⟨checked9152,checked9184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked9216,checked9248⟩,⟨checked9280,checked9312⟩⟩,⟨⟨checked9344,checked9376⟩,⟨checked9408,checked9440⟩⟩⟩,⟨⟨⟨checked9472,checked9504⟩,⟨checked9536,checked9568⟩⟩,⟨⟨checked9600,checked9632⟩,⟨checked9664,checked9696⟩⟩⟩⟩,⟨⟨⟨⟨checked9728,checked9760⟩,⟨checked9792,checked9824⟩⟩,⟨⟨checked9856,checked9888⟩,⟨checked9920,checked9952⟩⟩⟩,⟨⟨⟨checked9984,checked10016⟩,⟨checked10048,checked10080⟩⟩,⟨⟨checked10112,checked10144⟩,⟨checked10176,checked10208⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨checked10240,checked10272⟩,⟨checked10304,checked10336⟩⟩,⟨⟨checked10368,checked10400⟩,⟨checked10432,checked10464⟩⟩⟩,⟨⟨⟨checked10496,checked10528⟩,⟨checked10560,checked10592⟩⟩,⟨⟨checked10624,checked10656⟩,⟨checked10688,checked10720⟩⟩⟩⟩,⟨⟨⟨⟨checked10752,checked10784⟩,⟨checked10816,checked10848⟩⟩,⟨⟨checked10880,checked10912⟩,⟨checked10944,checked10976⟩⟩⟩,⟨⟨⟨checked11008,checked11040⟩,⟨checked11072,checked11104⟩⟩,⟨⟨checked11136,checked11168⟩,⟨checked11200,checked11232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked11264,checked11296⟩,⟨checked11328,checked11360⟩⟩,⟨⟨checked11392,checked11424⟩,⟨checked11456,checked11488⟩⟩⟩,⟨⟨⟨checked11520,checked11552⟩,⟨checked11584,checked11616⟩⟩,⟨⟨checked11648,checked11680⟩,⟨checked11712,checked11744⟩⟩⟩⟩,⟨⟨⟨⟨checked11776,checked11808⟩,⟨checked11840,checked11872⟩⟩,⟨⟨checked11904,checked11936⟩,⟨checked11968,checked12000⟩⟩⟩,⟨⟨⟨checked12032,checked12064⟩,⟨checked12096,checked12128⟩⟩,⟨⟨checked12160,checked12192⟩,⟨checked12224,checked12256⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨checked12288,checked12320⟩,⟨checked12352,checked12384⟩⟩,⟨⟨checked12416,checked12448⟩,⟨checked12480,checked12512⟩⟩⟩,⟨⟨⟨checked12544,checked12576⟩,⟨checked12608,checked12640⟩⟩,⟨⟨checked12672,checked12704⟩,⟨checked12736,checked12768⟩⟩⟩⟩,⟨⟨⟨⟨checked12800,checked12832⟩,⟨checked12864,checked12896⟩⟩,⟨⟨checked12928,checked12960⟩,⟨checked12992,checked13024⟩⟩⟩,⟨⟨⟨checked13056,checked13088⟩,⟨checked13120,checked13152⟩⟩,⟨⟨checked13184,checked13216⟩,⟨checked13248,checked13280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked13312,checked13344⟩,⟨checked13376,checked13408⟩⟩,⟨⟨checked13440,checked13472⟩,⟨checked13504,checked13536⟩⟩⟩,⟨⟨⟨checked13568,checked13600⟩,⟨checked13632,checked13664⟩⟩,⟨⟨checked13696,checked13728⟩,⟨checked13760,checked13792⟩⟩⟩⟩,⟨⟨⟨⟨checked13824,checked13856⟩,⟨checked13888,checked13920⟩⟩,⟨⟨checked13952,checked13984⟩,⟨checked14016,checked14048⟩⟩⟩,⟨⟨⟨checked14080,checked14112⟩,⟨checked14144,checked14176⟩⟩,⟨⟨checked14208,checked14240⟩,⟨checked14272,checked14304⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨checked14336,checked14368⟩,⟨checked14400,checked14432⟩⟩,⟨⟨checked14464,checked14496⟩,⟨checked14528,checked14560⟩⟩⟩,⟨⟨⟨checked14592,checked14624⟩,⟨checked14656,checked14688⟩⟩,⟨⟨checked14720,checked14752⟩,⟨checked14784,checked14816⟩⟩⟩⟩,⟨⟨⟨⟨checked14848,checked14880⟩,⟨checked14912,checked14944⟩⟩,⟨⟨checked14976,checked15008⟩,⟨checked15040,checked15072⟩⟩⟩,⟨⟨⟨checked15104,checked15136⟩,⟨checked15168,checked15200⟩⟩,⟨⟨checked15232,checked15264⟩,⟨checked15296,checked15328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked15360,checked15392⟩,⟨checked15424,checked15456⟩⟩,⟨⟨checked15488,checked15520⟩,⟨checked15552,checked15584⟩⟩⟩,⟨⟨⟨checked15616,checked15648⟩,⟨checked15680,checked15712⟩⟩,⟨⟨checked15744,checked15776⟩,⟨checked15808,checked15840⟩⟩⟩⟩,⟨⟨⟨⟨checked15872,checked15904⟩,⟨checked15936,checked15968⟩⟩,⟨⟨checked16000,checked16032⟩,⟨checked16064,checked16096⟩⟩⟩,⟨⟨⟨checked16128,checked16160⟩,⟨checked16192,checked16224⟩⟩,⟨⟨checked16256,checked16288⟩,⟨checked16320,checked16352⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem initial_clauses (P : Nat → Prop)
    (panels : ∀ k<15, fits P k) (short : hits P) (anchors : Excluded P fixed) : ∀ i<11023, Holds P (sourceClause i) := by
  intro i hi
  have f := of_span _ 14 0 i allChecked (Nat.zero_le _) (by omega)
  have pair : soundRule (route i)=true ∧ source (route i) &&& (sourceClause i ||| fixed)=source (route i) := by
    simpa [routeOK,hi] using f
  exact shorten (sourceH panels short _ pair.1) anchors pair.2
end Xor84Fifteen
end

section

namespace Sudoku81

/-- Check all binary words whose number of set bits, plus the offset, is at most five. -/
def visitSmall : Nat → Nat → (Nat → Bool) → Bool
  | 0, w, f => if 5 < w then true else f 0
  | n+1, w, f => if 5 < w then true else
      visitSmall n w (fun x => f (2*x)) && visitSmall n (w+1) (fun x => f (2*x+1))

theorem visitSmall_sound (n w : Nat) (f : Nat → Bool)
    (checked : visitSmall n w f = true) (m : Nat) (bound : m < 2^n)
    (weight : w + m.bitIndices.length ≤ 5) : f m = true := by
  induction n generalizing w m f with
  | zero =>
    have eq : m = 0 := by simpa using bound
    subst m
    simpa [visitSmall,show ¬5 < w by omega] using checked
  | succ n ih =>
    have hw : ¬5 < w := by omega
    simp only [visitSmall,if_neg hw,Bool.and_eq_true] at checked
    have divBound : m/2 < 2^n := by rw [Nat.pow_succ] at bound; omega
    by_cases even : m%2 = 0
    · have eq : 2*(m/2) = m := by omega
      have count : (m/2).bitIndices.length = m.bitIndices.length := by
        conv_rhs => rw [← eq, Nat.bitIndices_two_mul, List.length_map]
      have h := ih w (fun x => f (2*x)) checked.1 (m/2) divBound (by omega)
      exact eq ▸ h
    · have eq : 2*(m/2)+1 = m := by omega
      have count : (m/2).bitIndices.length + 1 = m.bitIndices.length := by
        conv_rhs => rw [← eq,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
      have h := ih (w+1) (fun x => f (2*x+1)) checked.2 (m/2) divBound (by omega)
      exact eq ▸ h

end Sudoku81
end

section

set_option autoImplicit false

namespace Sudoku81

abbrev Q := Fin 4
abbrev Cell := Q × Q × Q × Q
abbrev Symbol := Q × Q
abbrev Grid := Cell → Symbol

/-- The first and third coordinates identify the band and stack. -/
def Valid (g : Grid) : Prop :=
  (∀ a b c d c' d', g (a, b, c, d) = g (a, b, c', d') → c = c' ∧ d = d') ∧
  (∀ a b c d a' b', g (a, b, c, d) = g (a', b', c, d) → a = a' ∧ b = b') ∧
  (∀ a b c d b' d', g (a, b, c, d) = g (a, b', c, d') → b = b' ∧ d = d')

def Determines (g : Grid) (clues : Finset Cell) : Prop :=
  ∀ other : Grid, Valid other → (∀ p ∈ clues, other p = g p) → other = g

def xor4 (x y : Q) : Q := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem xor_left_cancel : ∀ a b c : Q, xor4 a b = xor4 a c → b = c := by decide
private theorem xor_right_cancel : ∀ a b c : Q, xor4 b a = xor4 c a → b = c := by decide
private theorem xor_comm : ∀ a b : Q, xor4 a b = xor4 b a := by decide

def grid : Grid := fun (a, b, c, d) => (xor4 a d, xor4 b c)

def Latin (f : Q → Q → Q) : Prop :=
  (∀ a, Function.Injective (f a)) ∧ (∀ b, Function.Injective (fun a => f a b))

theorem xor_latin : Latin xor4 :=
  ⟨fun a _ _ h => xor_left_cancel a _ _ h, fun b _ _ h => xor_right_cancel b _ _ h⟩

/-- Replace a panel indexed by the band and the column within a stack. -/
def replaceSecond (a₀ d₀ : Q) (f : Q → Q → Q) : Grid :=
  fun (a, b, c, d) => (xor4 a d, if a = a₀ ∧ d = d₀ then f b c else xor4 b c)

theorem replaceSecond_valid (a₀ d₀ : Q) (f : Q → Q → Q) (hf : Latin f) :
    Valid (replaceSecond a₀ d₀ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d c' d' h
    have hd := xor_left_cancel a d d' (congrArg Prod.fst h)
    subst d'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨hf.1 b (by simpa [replaceSecond, test] using h'), rfl⟩
    · exact ⟨xor_left_cancel b c c' (by simpa [replaceSecond, test] using h'), rfl⟩
  · intro a b c d a' b' h
    have ha := xor_right_cancel d a a' (congrArg Prod.fst h)
    subst a'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨rfl, hf.2 c (by simpa [replaceSecond, test] using h')⟩
    · exact ⟨rfl, xor_right_cancel c b b' (by simpa [replaceSecond, test] using h')⟩
  · intro a b c d b' d' h
    have hd := xor_left_cancel a d d' (congrArg Prod.fst h)
    subst d'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨hf.2 c (by simpa [replaceSecond, test] using h'), rfl⟩
    · exact ⟨xor_right_cancel c b b' (by simpa [replaceSecond, test] using h'), rfl⟩

theorem grid_valid : Valid grid := by
  have eq : replaceSecond 0 0 xor4 = grid := by
    funext p
    rcases p with ⟨a, b, c, d⟩
    simp [replaceSecond, grid]
  exact eq ▸ replaceSecond_valid 0 0 xor4 xor_latin

/-- Replacing the first symbol coordinate respects the same three house rules. -/
def replaceFirst (b₀ c₀ : Q) (f : Q → Q → Q) : Grid :=
  fun (a, b, c, d) => (if b = b₀ ∧ c = c₀ then f a d else xor4 a d, xor4 b c)

theorem replaceFirst_valid (b₀ c₀ : Q) (f : Q → Q → Q) (hf : Latin f) :
    Valid (replaceFirst b₀ c₀ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d c' d' h
    have hc := xor_left_cancel b c c' (congrArg Prod.snd h)
    subst c'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨rfl, hf.1 a (by simpa [replaceFirst, test] using h')⟩
    · exact ⟨rfl, xor_left_cancel a d d' (by simpa [replaceFirst, test] using h')⟩
  · intro a b c d a' b' h
    have hb := xor_right_cancel c b b' (congrArg Prod.snd h)
    subst b'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨hf.2 d (by simpa [replaceFirst, test] using h'), rfl⟩
    · exact ⟨xor_right_cancel d a a' (by simpa [replaceFirst, test] using h'), rfl⟩
  · intro a b c d b' d' h
    have hb := xor_right_cancel c b b' (congrArg Prod.snd h)
    subst b'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨rfl, hf.1 a (by simpa [replaceFirst, test] using h')⟩
    · exact ⟨rfl, xor_left_cancel a d d' (by simpa [replaceFirst, test] using h')⟩

theorem hits_changed {clues : Finset Cell} {other : Grid}
    (h : Determines grid clues) (hv : Valid other) (hne : other ≠ grid) :
    ∃ p ∈ clues, other p ≠ grid p := by
  classical
  by_contra hn
  apply hne (h other hv ?_)
  intro p hp
  by_contra hp'
  exact hn ⟨p, hp, hp'⟩


def rowOf (p : Cell) : Q × Q := (p.1, p.2.1)
def columnOf (p : Cell) : Q × Q := (p.2.2.1, p.2.2.2)
def boxOf (p : Cell) : Q × Q := (p.1, p.2.2.1)

def InjectiveIn (g : Grid) (house : Cell → Q × Q) : Prop :=
  ∀ p q, house p = house q → g p = g q → p = q

theorem valid_iff (g : Grid) :
    Valid g ↔ InjectiveIn g rowOf ∧ InjectiveIn g columnOf ∧ InjectiveIn g boxOf := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hr hg
      change (a,b) = (u,v) at hr
      have ⟨ha,hb⟩ := Prod.mk.inj hr
      subst u; subst v
      obtain ⟨hc,hd⟩ := h.1 a b c d w z hg
      subst w; subst z
      rfl
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hc hg
      change (c,d) = (w,z) at hc
      have ⟨hx,hy⟩ := Prod.mk.inj hc
      subst w; subst z
      obtain ⟨ha,hb⟩ := h.2.1 a b c d u v hg
      subst u; subst v
      rfl
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hh hg
      change (a,c) = (u,w) at hh
      have ⟨hx,hy⟩ := Prod.mk.inj hh
      subst u; subst w
      obtain ⟨hb,hd⟩ := h.2.2 a b c d v z hg
      subst v; subst z
      rfl
  · rintro ⟨hr, hc, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d u v eq
      have h := hr (a,b,c,d) (a,b,u,v) rfl eq
      exact ⟨congrArg (fun p : Cell => p.2.2.1) h, congrArg (fun p : Cell => p.2.2.2) h⟩
    · intro a b c d u v eq
      have h := hc (a,b,c,d) (u,v,c,d) rfl eq
      exact ⟨congrArg (fun p : Cell => p.1) h, congrArg (fun p : Cell => p.2.1) h⟩
    · intro a b c d u v eq
      have h := hb (a,b,c,d) (a,u,c,v) rfl eq
      exact ⟨congrArg (fun p : Cell => p.2.1) h, congrArg (fun p : Cell => p.2.2.2) h⟩

private theorem xor_assoc' : ∀ a b c : Q, xor4 (xor4 a b) c = xor4 a (xor4 b c) := by decide
private theorem xor_swap : ∀ a b c : Q, xor4 (xor4 a b) c = xor4 (xor4 a c) b := by decide

def rowMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (a,b,xor4 c y,xor4 d x)
def colMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (xor4 a x,xor4 b y,c,d)
def boxMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (a,xor4 b y,c,xor4 d x)

def toggle (x y : Q) (v : Symbol) : Symbol := (xor4 v.1 x, xor4 v.2 y)

def switch (x y : Q) (support : Finset Cell) (p : Cell) : Symbol :=
  if p ∈ support then toggle x y (grid p) else grid p

private theorem mate_preserves (house : Cell → Q × Q) (mate : Cell → Cell)
    (x y : Q) (support : Finset Cell)
    (hg : InjectiveIn grid house) (hi : Function.Injective mate)
    (hs : ∀ p ∈ support, mate p ∈ support)
    (hh : ∀ p, house (mate p) = house p)
    (hv : ∀ p, grid (mate p) = toggle x y (grid p)) :
    InjectiveIn (switch x y support) house := by
  intro p q hpq hval
  unfold switch at hval
  by_cases hp : p ∈ support <;> by_cases hq : q ∈ support
  · rw [if_pos hp, if_pos hq, ← hv p, ← hv q] at hval
    exact hi (hg _ _ (by rw [hh, hh, hpq]) hval)
  · rw [if_pos hp, if_neg hq, ← hv p] at hval
    have eq := hg (mate p) q (by rw [hh, hpq]) hval
    exact False.elim (hq (eq ▸ hs p hp))
  · rw [if_neg hp, if_pos hq, ← hv q] at hval
    have eq := hg p (mate q) (by rw [hh, hpq]) hval
    exact False.elim (hp (eq.symm ▸ hs q hq))
  · rw [if_neg hp, if_neg hq] at hval
    exact hg _ _ hpq hval

theorem switch_valid (x y : Q) (support : Finset Cell)
    (hr : ∀ p ∈ support, rowMate x y p ∈ support)
    (hc : ∀ p ∈ support, colMate x y p ∈ support)
    (hb : ∀ p ∈ support, boxMate x y p ∈ support) :
    Valid (switch x y support) := by
  obtain ⟨hrow,hcol,hbox⟩ := (valid_iff grid).mp grid_valid
  apply (valid_iff _).mpr
  refine ⟨mate_preserves rowOf (rowMate x y) x y support hrow ?_ hr ?_ ?_,
    mate_preserves columnOf (colMate x y) x y support hcol ?_ hc ?_ ?_,
    mate_preserves boxOf (boxMate x y) x y support hbox ?_ hb ?_ ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [rowMate, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,hc,hd⟩ := eq
    rw [xor_right_cancel y _ _ hc, xor_right_cancel x _ _ hd]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [rowMate, grid, toggle, xor_assoc']
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [colMate, Prod.mk.injEq] at eq
    obtain ⟨ha,hb,rfl,rfl⟩ := eq
    rw [xor_right_cancel x _ _ ha, xor_right_cancel y _ _ hb]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [colMate, grid, toggle, xor_swap]
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [boxMate, Prod.mk.injEq] at eq
    obtain ⟨rfl,hb,rfl,hd⟩ := eq
    rw [xor_right_cancel y _ _ hb, xor_right_cancel x _ _ hd]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [boxMate, grid, toggle, xor_swap, xor_assoc']
    rw [xor_comm d x]

theorem must_hit_switch {clues support : Finset Cell} {x y : Q}
    (h : Determines grid clues) (hne : support.Nonempty) (hxy : (x,y) ≠ (0,0))
    (hr : ∀ p ∈ support, rowMate x y p ∈ support)
    (hc : ∀ p ∈ support, colMate x y p ∈ support)
    (hb : ∀ p ∈ support, boxMate x y p ∈ support) :
    ∃ p ∈ clues, p ∈ support := by
  have zero : ∀ a : Q, xor4 a 0 = a := by decide
  obtain ⟨p,hp⟩ := hne
  have diff : switch x y support ≠ grid := by
    intro eq
    have rel := congrFun eq p
    rw [switch, if_pos hp] at rel
    have h1 := congrArg Prod.fst rel
    have h2 := congrArg Prod.snd rel
    change xor4 (grid p).1 x = (grid p).1 at h1
    change xor4 (grid p).2 y = (grid p).2 at h2
    exact hxy (Prod.ext (xor_left_cancel _ _ 0 (h1.trans (zero _).symm))
      (xor_left_cancel _ _ 0 (h2.trans (zero _).symm)))
  obtain ⟨q,hq,hval⟩ := hits_changed h (switch_valid x y support hr hc hb) diff
  refine ⟨q,hq,?_⟩
  by_contra hn
  exact hval (if_neg hn)



theorem must_hit_second {clues : Finset Cell} (h : Determines grid clues)
    (a₀ d₀ : Q) (f : Q → Q → Q) (hf : Latin f) (hdiff : f ≠ xor4) :
    ∃ b c, (a₀,b,c,d₀) ∈ clues ∧ f b c ≠ xor4 b c := by
  have hd : replaceSecond a₀ d₀ f ≠ grid := by
    intro eq
    apply hdiff
    funext b c
    have e := congrArg Prod.snd (congrFun eq (a₀,b,c,d₀))
    simpa [replaceSecond, grid] using e
  obtain ⟨⟨a,b,c,d⟩,hp,hval⟩ := hits_changed h (replaceSecond_valid a₀ d₀ f hf) hd
  by_cases test : a = a₀ ∧ d = d₀
  · obtain ⟨rfl,rfl⟩ := test
    exact ⟨b,c,hp,by simpa [replaceSecond, grid] using hval⟩
  · exact False.elim (hval (by simp [replaceSecond, grid, test]))

theorem must_hit_first {clues : Finset Cell} (h : Determines grid clues)
    (b₀ c₀ : Q) (f : Q → Q → Q) (hf : Latin f) (hdiff : f ≠ xor4) :
    ∃ a d, (a,b₀,c₀,d) ∈ clues ∧ f a d ≠ xor4 a d := by
  have hd : replaceFirst b₀ c₀ f ≠ grid := by
    intro eq
    apply hdiff
    funext a d
    have e := congrArg Prod.fst (congrFun eq (a,b₀,c₀,d))
    simpa [replaceFirst, grid] using e
  obtain ⟨⟨a,b,c,d⟩,hp,hval⟩ := hits_changed h (replaceFirst_valid b₀ c₀ f hf) hd
  by_cases test : b = b₀ ∧ c = c₀
  · obtain ⟨rfl,rfl⟩ := test
    exact ⟨a,d,hp,by simpa [replaceFirst, grid] using hval⟩
  · exact False.elim (hval (by simp [replaceFirst, grid, test]))


end Sudoku81

end

section

namespace Sudoku81

abbrev Pair := Q × Q

def panelKey (second : Bool) (p : Cell) : Pair :=
  if second then (p.1, p.2.2.2) else (p.2.1, p.2.2.1)

def slot (second : Bool) (key t : Pair) : Cell :=
  if second then (key.1,t.1,t.2,key.2) else (t.1,key.1,key.2,t.2)

def selected (clues : Finset Cell) (second : Bool) (key : Pair) : Finset Pair :=
  Finset.univ.filter fun t => slot second key t ∈ clues

theorem selected_card (clues : Finset Cell) (second : Bool) (key : Pair) :
    (selected clues second key).card = (clues.filter (fun p => panelKey second p = key)).card := by
  apply Finset.card_bij (fun t _ => slot second key t)
  · intro t h
    rcases key with ⟨a,b⟩
    cases second <;> simpa [selected,slot,panelKey] using h
  · intro x hx y hy eq
    cases second <;> simpa [slot,Prod.ext_iff] using eq
  · rintro ⟨a,b,c,d⟩ h
    rcases key with ⟨u,v⟩
    cases second
    · obtain ⟨hp,rfl,rfl⟩ := (show (a,b,c,d) ∈ clues ∧ b = u ∧ c = v by simpa [panelKey] using h)
      exact ⟨(a,d),by simpa [selected,slot] using hp,rfl⟩
    · obtain ⟨hp,rfl,rfl⟩ := (show (a,b,c,d) ∈ clues ∧ a = u ∧ d = v by simpa [panelKey] using h)
      exact ⟨(b,c),by simpa [selected,slot] using hp,rfl⟩

theorem sum_selected (clues : Finset Cell) (second : Bool) :
    ∑ k : Pair, (selected clues second k).card = clues.card := by
  simp_rw [selected_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := panelKey second)
    (t := Finset.univ) (s := clues) (fun _ _ => Finset.mem_univ _)).symm

theorem five_each {clues : Finset Cell} {second : Bool} (total : clues.card ≤ 80)
    (lower : ∀ k, 5 ≤ (selected clues second k).card) (k : Pair) :
    (selected clues second k).card = 5 := by
  by_contra hn
  have strict : (∑ _ : Pair, (5 : Nat)) < ∑ j : Pair, (selected clues second j).card :=
    Finset.sum_lt_sum (fun j _ => lower j) ⟨k,Finset.mem_univ _,by have := lower k; omega⟩
  rw [sum_selected] at strict
  have card : (∑ _ : Pair, (5 : Nat)) = 80 := by decide
  omega

def moveCell (u v : Q ≃ Q) : Cell ≃ Cell where
  toFun := fun (a,b,c,d) => (a,u b,v c,d)
  invFun := fun (a,b,c,d) => (a,u.symm b,v.symm c,d)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp

def moveSymbol (w : Q ≃ Q) : Symbol ≃ Symbol := Equiv.prodCongr (Equiv.refl _) w

theorem determines_move {clues : Finset Cell} (hd : Determines grid clues)
    (u v w : Q ≃ Q) (hx : ∀ b c, w (xor4 b c) = xor4 (u b) (v c)) :
    Determines grid (clues.map (moveCell u v).toEmbedding) := by
  intro other hv hclues
  let back : Grid := fun p => (moveSymbol w).symm (other (moveCell u v p))
  have hb : Valid back := by
    refine ⟨?_,?_,?_⟩
    · intro a b c d c' d' he
      obtain ⟨h1,h2⟩ := hv.1 a (u b) (v c) d (v c') d' ((moveSymbol w).symm.injective he)
      exact ⟨v.injective h1,h2⟩
    · intro a b c d a' b' he
      obtain ⟨h1,h2⟩ := hv.2.1 a (u b) (v c) d a' (u b') ((moveSymbol w).symm.injective he)
      exact ⟨h1,u.injective h2⟩
    · intro a b c d b' d' he
      obtain ⟨h1,h2⟩ := hv.2.2 a (u b) (v c) d (u b') d' ((moveSymbol w).symm.injective he)
      exact ⟨u.injective h1,h2⟩
  have commute (p : Cell) : (moveSymbol w) (grid p) = grid (moveCell u v p) := by
    rcases p with ⟨a,b,c,d⟩
    exact Prod.ext rfl (hx b c)
  have eq := hd back hb (by
    intro p hp
    change (moveSymbol w).symm (other (moveCell u v p)) = grid p
    have same : other (moveCell u v p) = grid (moveCell u v p) :=
      hclues (moveCell u v p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [same, ← commute, Equiv.symm_apply_apply])
  funext p
  obtain ⟨q,rfl⟩ := (moveCell u v).surjective p
  rw [← commute]
  exact ((moveSymbol w).symm_apply_eq).mp (congrFun eq q)

end Sudoku81
end

section

namespace Sudoku81

def pairIndex (p : Pair) : Nat := 4 * p.1.val + p.2.val

theorem pairIndex_inj : Function.Injective pairIndex := by
  intro p q eq
  have : ∀ x y : Pair, pairIndex x = pairIndex y → x = y := by decide
  exact this p q eq

private def pack : List Pair → Nat
  | [] => 0
  | p :: ps => 2^(pairIndex p) ||| pack ps

private theorem pack_bit (xs : List Pair) (i : Nat) :
    (pack xs).testBit i = true ↔ ∃ p ∈ xs, pairIndex p = i := by
  induction xs with
  | nil => simp [pack]
  | cons p ps ih =>
    simp only [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (eq | ⟨q,hq,eq⟩)
      · exact ⟨p,Or.inl rfl,eq⟩
      · exact ⟨q,Or.inr hq,eq⟩
    · rintro ⟨q,rfl|hq,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨q,hq,eq⟩

private theorem pack_lt (xs : List Pair) : pack xs < 2 ^ 16 := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    apply Nat.or_lt_two_pow _ ih
    have small : ∀ q : Pair, 2 ^ pairIndex q < (2 : Nat)^16 := by decide
    exact small p

noncomputable def panelMask (s : Finset Pair) : Fin 65536 :=
  ⟨pack s.toList,pack_lt s.toList⟩

theorem panelMask_bit (s : Finset Pair) (p : Pair) :
    (panelMask s).val.testBit (pairIndex p) = true ↔ p ∈ s := by
  change (pack s.toList).testBit _ = true ↔ _
  rw [pack_bit]
  constructor
  · rintro ⟨q,hq,eq⟩
    simpa [← pairIndex_inj eq] using hq
  · exact fun h => ⟨p,Finset.mem_toList.mpr h,rfl⟩

theorem panelMask_pop (s : Finset Pair) : (panelMask s).val.bitIndices.length = s.card := by
  have e : (panelMask s).val.bitIndices.toFinset = s.image pairIndex := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_image]
    change (pack s.toList).testBit i = true ↔ _
    simpa using pack_bit s.toList i
  rw [← List.toFinset_card_of_nodup (Nat.bitIndices_nodup), e,
    Finset.card_image_of_injective _ pairIndex_inj]

end Sudoku81
end

section

namespace Sudoku81

def witnesses : List (Nat × Nat) := [(51, 458142945), (204, 458154420), (1285, 460108230), (1632, 460492260), (2448, 462254820), (2570, 466006380), (13056, 508277220), (20560, 961450980), (24582, 659468760), (32235, 916244835), (32445, 768768135), (36873, 3629035815), (41120, 2471377380), (48510, 3526199160), (48855, 2620810185), (52224, 1260302820), (55230, 3378722460), (56295, 2022125010), (59355, 2272842285), (60285, 1674157110)]
def shapes : List Nat := [5251, 5254, 5258, 5266, 5282, 5314, 5506, 5762, 6181, 6182, 6188, 6196, 6244, 6308, 6436, 6692, 7204, 7298, 9241, 9242, 9244, 9272, 9304, 9368, 9496, 9752, 10307, 10309, 10313, 10321, 10337, 10433, 10561, 10817, 11288, 11329, 13336, 13442, 14372, 14401, 16681, 16682, 16684, 16696, 16744, 16808, 17027, 17029, 17033, 17041, 17057, 17089, 17192, 17281, 17704, 18049, 18728, 19073, 20776, 21121, 21634, 22564, 24872, 25217, 25624, 26689, 33091, 33094, 33098, 33106, 33122, 33218, 33301, 33302, 33308, 33332, 33364, 33428, 33556, 33602, 34114, 34324, 35138, 35348, 37186, 37396, 38018, 38948, 41282, 41492, 42008, 43073, 49448, 49474, 49684, 49793]
def hitsPanels (m : Nat) := witnesses.all fun e => m &&& e.1 != 0
def shapeTest (m : Nat) := !hitsPanels m || shapes.contains m

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_shapes : visitSmall 16 0 shapeTest = true := by decide +kernel

def squareFrom (code : Nat) (b c : Q) : Q :=
  ⟨(code >>> (2 * pairIndex (b,c))) % 4, Nat.mod_lt _ (by decide)⟩

def WitnessFacts (e : Nat × Nat) : Prop :=
  (∀ a b c, squareFrom e.2 a b = squareFrom e.2 a c → b = c) ∧
  (∀ b a c, squareFrom e.2 a b = squareFrom e.2 c b → a = c) ∧
  (∃ b c, squareFrom e.2 b c ≠ xor4 b c) ∧
  (∀ b c, squareFrom e.2 b c ≠ xor4 b c → e.1.testBit (pairIndex (b,c)) = true)

instance (e : Nat × Nat) : Decidable (WitnessFacts e) := by unfold WitnessFacts; infer_instance

set_option maxHeartbeats 0 in
theorem witness_facts (e : Nat × Nat) (he : e ∈ witnesses) : WitnessFacts e := by
  have allFacts : witnesses.all (fun t => decide (WitnessFacts t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allFacts e he)

theorem panel_hits {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    hitsPanels (panelMask (selected s second k)).val = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨row,col,⟨b,c,hne⟩,bits⟩ := witness_facts e he
  have lat : Latin (squareFrom e.2) := ⟨fun i _ _ => row i _ _, fun i _ _ => col i _ _⟩
  have diff : squareFrom e.2 ≠ xor4 := fun eq => hne (congrFun (congrFun eq b) c)
  have hit : ∃ t ∈ selected s second k, e.1.testBit (pairIndex t) = true := by
    rcases k with ⟨u,v⟩
    cases second
    · obtain ⟨i,j,hc,hn⟩ := must_hit_first hd u v _ lat diff
      exact ⟨(i,j),by simpa [selected,slot] using hc,bits i j hn⟩
    · obtain ⟨i,j,hc,hn⟩ := must_hit_second hd u v _ lat diff
      exact ⟨(i,j),by simpa [selected,slot] using hc,bits i j hn⟩
  obtain ⟨t,ht,bt⟩ := hit
  apply bne_iff_ne.mpr
  intro hz
  have yes := (panelMask_bit _ t).mpr ht
  have hb : ((panelMask (selected s second k)).val &&& e.1).testBit (pairIndex t) = true := by
    rw [Nat.testBit_and,yes,bt]; rfl
  simp [hz] at hb

theorem shape_or_six {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    (panelMask (selected s second k)).val ∈ shapes ∨ 6 ≤ (selected s second k).card := by
  by_cases h : 6 ≤ (selected s second k).card
  · exact Or.inr h
  left
  let m := panelMask (selected s second k)
  have weight : 0 + m.val.bitIndices.length ≤ 5 := by
    dsimp [m]; rw [panelMask_pop]; omega
  have checked := visitSmall_sound 16 0 shapeTest checked_shapes m.val m.isLt weight
  simpa [shapeTest,m,panel_hits hd] using checked

theorem shapes_five (m : Nat) (hm : m ∈ shapes) : m.bitIndices.length = 5 := by
  have check : shapes.all (fun t => t.bitIndices.length == 5) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp check _ hm)

theorem panel_lower {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    5 ≤ (selected s second k).card := by
  rcases shape_or_six hd second k with h | h
  · have eq := shapes_five _ h
    rw [panelMask_pop] at eq
    omega
  · omega

theorem panel_shape {s : Finset Cell} (hd : Determines grid s) (hs : s.card ≤ 80)
    (second : Bool) (k : Pair) : (panelMask (selected s second k)).val ∈ shapes := by
  rcases shape_or_six hd second k with h | h
  · exact h
  · have eq := five_each hs (panel_lower hd second) k
    omega

end Sudoku81
end

section

namespace Sudoku81

def canonical : Nat := 33091
structure Move where
  mask : Nat
  rows : Nat
  cols : Nat
  digits : Nat

def moves : List Move := [⟨5251,180,180,180⟩, ⟨5254,108,198,198⟩, ⟨5258,216,39,39⟩, ⟨5266,147,108,147⟩, ⟨5282,114,114,216⟩, ⟨5314,225,75,30⟩, ⟨5506,141,216,141⟩, ⟨5762,198,147,57⟩, ⟨6181,156,156,156⟩, ⟨6182,120,210,210⟩, ⟨6188,228,27,27⟩, ⟨6196,177,228,177⟩, ⟨6244,210,135,45⟩, ⟨6308,99,54,201⟩, ⟨6436,135,120,135⟩, ⟨6692,201,99,54⟩, ⟨7204,78,78,228⟩, ⟨7298,75,30,225⟩, ⟨9241,120,120,120⟩, ⟨9242,156,99,99⟩, ⟨9244,228,78,78⟩, ⟨9272,177,177,228⟩, ⟨9304,99,201,54⟩, ⟨9368,210,45,135⟩, ⟨9496,201,156,201⟩, ⟨9752,135,210,45⟩, ⟨10307,180,225,225⟩, ⟨10309,216,141,141⟩, ⟨10313,108,57,57⟩, ⟨10321,114,216,114⟩, ⟨10337,147,147,108⟩, ⟨10433,225,30,75⟩, ⟨10561,198,108,198⟩, ⟨10817,141,114,39⟩, ⟨11288,78,27,177⟩, ⟨11329,75,75,180⟩, ⟨13336,27,228,27⟩, ⟨13442,30,225,75⟩, ⟨14372,27,177,78⟩, ⟨14401,30,180,30⟩, ⟨16681,108,108,108⟩, ⟨16682,216,114,114⟩, ⟨16684,180,75,75⟩, ⟨16696,225,180,225⟩, ⟨16744,147,198,57⟩, ⟨16808,114,39,141⟩, ⟨17027,228,177,177⟩, ⟨17029,156,201,201⟩, ⟨17033,120,45,45⟩, ⟨17041,210,120,210⟩, ⟨17057,99,99,156⟩, ⟨17089,177,78,27⟩, ⟨17192,75,225,30⟩, ⟨17281,78,228,78⟩, ⟨17704,141,141,216⟩, ⟨18049,135,135,120⟩, ⟨18728,198,57,147⟩, ⟨19073,201,54,99⟩, ⟨20776,39,216,39⟩, ⟨21121,54,156,54⟩, ⟨21634,39,141,114⟩, ⟨22564,54,201,99⟩, ⟨24872,57,147,198⟩, ⟨25217,45,210,135⟩, ⟨25624,45,135,210⟩, ⟨26689,57,198,147⟩, ⟨33091,228,228,228⟩, ⟨33094,120,135,135⟩, ⟨33098,156,54,54⟩, ⟨33106,99,156,99⟩, ⟨33122,210,210,120⟩, ⟨33218,177,27,78⟩, ⟨33301,216,216,216⟩, ⟨33302,108,147,147⟩, ⟨33308,180,30,30⟩, ⟨33332,225,225,180⟩, ⟨33364,114,141,39⟩, ⟨33428,147,57,198⟩, ⟨33556,75,180,75⟩, ⟨33602,78,177,27⟩, ⟨34114,201,201,156⟩, ⟨34324,198,198,108⟩, ⟨35138,135,45,210⟩, ⟨35348,141,39,114⟩, ⟨37186,45,120,45⟩, ⟨37396,57,108,57⟩, ⟨38018,57,57,108⟩, ⟨38948,45,45,120⟩, ⟨41282,54,99,201⟩, ⟨41492,39,114,141⟩, ⟨42008,54,54,156⟩, ⟨43073,39,39,216⟩, ⟨49448,30,30,180⟩, ⟨49474,27,78,177⟩, ⟨49684,30,75,225⟩, ⟨49793,27,27,228⟩]
def fromCode (n : Nat) (i : Q) : Q := ⟨(n >>> (2*i.val))%4, Nat.mod_lt _ (by decide)⟩

def Move.Valid (t : Move) : Prop :=
  Function.Bijective (fromCode t.rows) ∧ Function.Bijective (fromCode t.cols) ∧
  Function.Bijective (fromCode t.digits) ∧
  (∀ b c, fromCode t.digits (xor4 b c) = xor4 (fromCode t.rows b) (fromCode t.cols c)) ∧
  (∀ b c, t.mask.testBit (pairIndex (b,c)) =
    canonical.testBit (pairIndex (fromCode t.rows b,fromCode t.cols c)))

instance (t : Move) : Decidable t.Valid := by
  unfold Move.Valid Function.Bijective Function.Injective Function.Surjective; infer_instance

set_option maxHeartbeats 0 in
theorem moves_valid (t : Move) (ht : t ∈ moves) : t.Valid := by
  have ok : moves.all (fun u => decide u.Valid) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok t ht)

theorem moves_cover (m : Nat) (hm : m ∈ shapes) : ∃ t ∈ moves, t.mask = m := by
  have ok : shapes.all (fun k => moves.any (fun t => t.mask == k)) = true := by decide +kernel
  simpa using List.any_eq_true.mp (List.all_eq_true.mp ok m hm)

def Normal (s : Finset Cell) : Prop :=
  ∀ b c : Q, (0,b,c,0) ∈ s ↔ canonical.testBit (pairIndex (b,c)) = true

theorem normalize {s : Finset Cell} (hd : Determines grid s) (hs : s.card ≤ 80) :
    ∃ t : Finset Cell, Determines grid t ∧ t.card ≤ 80 ∧ Normal t := by
  let localSet := selected s true (0,0)
  obtain ⟨t,ht,he⟩ := moves_cover _ (panel_shape hd hs true (0,0))
  obtain ⟨hr,hc,hw,hcomm,hbits⟩ := moves_valid t ht
  let u := Equiv.ofBijective (fromCode t.rows) hr
  let v := Equiv.ofBijective (fromCode t.cols) hc
  let w := Equiv.ofBijective (fromCode t.digits) hw
  refine ⟨s.map (moveCell u v).toEmbedding, determines_move hd u v w hcomm, by simpa using hs, ?_⟩
  intro b c
  obtain ⟨i,rfl⟩ := u.surjective b
  obtain ⟨j,rfl⟩ := v.surjective c
  have eq := hbits i j
  rw [he] at eq
  rw [Finset.mem_map_equiv]
  change (0,u.symm (u i),v.symm (v j),0) ∈ s ↔ _
  rw [u.symm_apply_apply,v.symm_apply_apply]
  change (0,i,j,0) ∈ s ↔ canonical.testBit (pairIndex (fromCode t.rows i,fromCode t.cols j)) = true
  rw [← eq]
  have h := (panelMask_bit localSet (i,j)).symm
  simpa [localSet,selected,slot] using h

end Sudoku81
end

section
set_option Elab.async false
set_option maxHeartbeats 0
namespace Xor84Incidence
open Sudoku81

def digit (x k : Nat) : Q := ⟨(x >>> k)%4,Nat.mod_lt _ (by decide)⟩
def cell (x : Nat) : Cell := (digit x 6,digit x 4,digit x 2,digit x 0)
def idx (p : Cell) := 64*p.1.val+16*p.2.1.val+4*p.2.2.1.val+p.2.2.2.val
def shift (p t : Cell) : Cell := (xor4 p.1 t.1,xor4 p.2.1 t.2.1,
  xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
theorem idx_lt (p : Cell) : idx p < 256 := by
  have a:=p.1.isLt; have b:=p.2.1.isLt; have c:=p.2.2.1.isLt; have d:=p.2.2.2.isLt
  unfold idx; omega
theorem roundtrip : ∀ p : Cell, cell (idx p)=p := by decide +kernel
private theorem component (a b k : Nat) : digit (a ^^^ b) k = xor4 (digit a k) (digit b k) := by
  apply Fin.ext
  change ((a ^^^ b) >>> k) % (2^2) = ((((a >>> k)%(2^2)) ^^^ ((b >>> k)%(2^2))) % (2^2))
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor]
  by_cases h : i<2 <;> simp [h]
theorem cell_xor (a b : Nat) : cell (a ^^^ b) = shift (cell a) (cell b) := by
  simp [cell,shift,component]
theorem cell_mod (n : Nat) : cell (n%256)=cell n := by
  simp only [cell,digit,Prod.mk.injEq,Fin.mk.injEq,Nat.shiftRight_eq_div_pow]
  norm_num <;> omega
private theorem twice : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
theorem unshift (p : Cell) (t : Nat) : cell ((idx (shift p (cell t)) ^^^ t)%256)=p := by
  rw [cell_mod,cell_xor,roundtrip]
  rcases p with ⟨a,b,c,d⟩
  simp [shift,twice]

theorem determining_hits (s : Finset Cell) (hd : Determines grid s)
    (m : Nat) (listed : m ∈ ([0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111] : List Nat)) (xs : List Nat)
    (facts : ∀ i<256, m.testBit i=true → i∈xs) (t : Nat) :
    ∃ x∈xs, cell ((x ^^^ t)%256)∈s := by
  classical
  by_contra! empty
  have avoid (p : Cell) (hp : p∈s) : m.testBit (idx (shift p (cell t)))=false := by
    by_contra neg
    have hb : m.testBit (idx (shift p (cell t)))=true := by
      cases he : m.testBit (idx (shift p (cell t))) <;> simp_all
    have hn:=empty _ (facts _ (idx_lt _) hb)
    rw [unshift] at hn
    exact hn hp
  obtain ⟨other,valid,diff,_,dis⟩ := sudoku16_xor_avoiding_any_of_the_1504_short_changes_gives_an_alternative m listed (cell t) s avoid
  apply diff
  apply hd other valid
  intro p hp
  by_contra ne
  exact Finset.disjoint_left.mp dis hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
end Xor84Incidence
end

section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence

abbrev shortMasks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
def Hits (s : Finset Cell) : Prop := ∀ m ∈ shortMasks, ∀ t : Cell,
  ∃ p ∈ s, m.testBit (idx (shift p t)) = true

theorem numerical_hit {s : Finset Cell} (hits : Hits s) {m : Nat} (listed : m ∈ shortMasks)
    (xs : List Nat) (facts : ∀ i < 256, m.testBit i = true → i ∈ xs) (t : Nat) :
    ∃ x ∈ xs, cell ((x ^^^ t) % 256) ∈ s := by
  obtain ⟨p,hp,bit⟩ := hits m listed (cell t)
  exact ⟨idx (shift p (cell t)), facts _ (idx_lt _) bit, (unshift p t).symm ▸ hp⟩

private structure Row where
  panel : Nat
  mask : Nat
  offset : Cell

private def rows : Bool → List Row
  | false => [⟨51,0x30000000000000003,(0,0,0,0)⟩,⟨204,0x30000000000000003,(0,0,0,2)⟩,⟨1285,0x500000000000000000000000000000005,(0,0,0,0)⟩,⟨1632,0x9000000000000000000000000000000000000000000000009,(1,0,0,1)⟩,⟨2448,0x9000000000000000000000000000000000000000000000009,(1,0,0,0)⟩,⟨2570,0x500000000000000000000000000000005,(0,0,0,1)⟩,⟨13056,0x30000000000000003,(2,0,0,0)⟩,⟨20560,0x500000000000000000000000000000005,(1,0,0,0)⟩,⟨24582,0x9000000000000000000000000000000000000000000000009,(0,0,0,1)⟩,⟨32235,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,1)⟩,⟨32445,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,2)⟩,⟨36873,0x9000000000000000000000000000000000000000000000009,(0,0,0,0)⟩,⟨41120,0x500000000000000000000000000000005,(1,0,0,1)⟩,⟨48510,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,3)⟩,⟨48855,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,0)⟩,⟨52224,0x30000000000000003,(2,0,0,2)⟩,⟨55230,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,3)⟩,⟨56295,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,0)⟩,⟨59355,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,1)⟩,⟨60285,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,2)⟩]
  | true => [⟨51,0x110011,(0,0,0,0)⟩,⟨204,0x110011,(0,0,2,0)⟩,⟨1285,0x10100000101,(0,0,0,0)⟩,⟨1632,0x1001000000001001,(0,1,1,0)⟩,⟨2448,0x1001000000001001,(0,1,0,0)⟩,⟨2570,0x10100000101,(0,0,1,0)⟩,⟨13056,0x110011,(0,2,0,0)⟩,⟨20560,0x10100000101,(0,1,0,0)⟩,⟨24582,0x1001000000001001,(0,0,1,0)⟩,⟨32235,0x1011111011010111,(0,0,1,0)⟩,⟨32445,0x1101101111100111,(0,0,2,0)⟩,⟨36873,0x1001000000001001,(0,0,0,0)⟩,⟨41120,0x10100000101,(0,1,1,0)⟩,⟨48510,0x1101101111100111,(0,0,3,0)⟩,⟨48855,0x1011111011010111,(0,0,0,0)⟩,⟨52224,0x110011,(0,2,2,0)⟩,⟨55230,0x1011111011010111,(0,0,3,0)⟩,⟨56295,0x1101101111100111,(0,0,0,0)⟩,⟨59355,0x1101101111100111,(0,0,1,0)⟩,⟨60285,0x1011111011010111,(0,0,2,0)⟩]

private def Correct (b : Bool) (r : Row) : Prop := r.mask ∈ shortMasks ∧
  ∀ p : Cell, r.mask.testBit (idx (shift p r.offset)) = true →
    panelKey b p = (0,0) ∧ r.panel.testBit (pairIndex (panelKey (!b) p)) = true

private instance (b : Bool) (r : Row) : Decidable (Correct b r) := by unfold Correct; infer_instance

private theorem row_sound (b : Bool) (r : Row) (hr : r ∈ rows b) : Correct b r := by
  have check : ∀ d : Bool, (rows d).all (fun t => decide (Correct d t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check b) r hr)

private theorem row_present (b : Bool) (e : Nat × Nat) (he : e ∈ witnesses) :
    ∃ r ∈ rows b, r.panel = e.1 := by
  have check : ∀ d : Bool, witnesses.all (fun e => (rows d).any (fun r => r.panel == e.1)) = true := by decide +kernel
  obtain ⟨r, hr, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp (check b) e he)
  exact ⟨r, hr, beq_iff_eq.mp hw⟩

private theorem assoc (p t u : Cell) : shift p (shift t u) = shift (shift p t) u := by
  have h : ∀ a b c : Q, xor4 a (xor4 b c) = xor4 (xor4 a b) c := by decide +kernel
  simp [shift,h]

private theorem recover (d : Bool) (k : Pair) (p : Cell)
    (h : panelKey d (shift p (slot d k (0,0))) = (0,0)) :
    slot d k (panelKey (!d) (shift p (slot d k (0,0)))) = p := by
  have zero : ∀ a : Q, xor4 a 0 = a := by decide +kernel
  have eq : ∀ a b : Q, xor4 a b = 0 ↔ a = b := by decide +kernel
  rcases k with ⟨j,l⟩
  rcases p with ⟨a,b,c,e⟩
  cases d <;> simp_all [panelKey,slot,shift,zero,eq]

theorem panel_hits_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    hitsPanels (panelMask (selected s b k)).val = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨r,hr,hw⟩ := row_present b e he
  obtain ⟨listed,loc⟩ := row_sound b r hr
  obtain ⟨p,hp,bit⟩ := hits r.mask listed (shift (slot b k (0,0)) r.offset)
  rw [assoc] at bit
  obtain ⟨key,inside⟩ := loc _ bit
  let j := panelKey (!b) (shift p (slot b k (0,0)))
  have selected_bit : j ∈ selected s b k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change slot b k (panelKey (!b) (shift p (slot b k (0,0)))) ∈ s
    rwa [recover b k p key]
  have clue := (panelMask_bit _ j).mpr selected_bit
  have local_bit : e.1.testBit (pairIndex j) = true := by simpa only [←hw] using inside
  apply bne_iff_ne.mpr
  intro empty
  have marked : ((panelMask (selected s b k)).val &&& e.1).testBit (pairIndex j) = true := by
    rw [Nat.testBit_and,clue,local_bit]; rfl
  simp [empty] at marked

theorem shape_or_six_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    (panelMask (selected s b k)).val ∈ shapes ∨ 6 ≤ (selected s b k).card := by
  by_cases large : 6 ≤ (selected s b k).card
  · exact Or.inr large
  left
  let m := panelMask (selected s b k)
  have weight : 0 + m.val.bitIndices.length ≤ 5 := by dsimp [m]; rw [panelMask_pop]; omega
  have checked := visitSmall_sound 16 0 shapeTest checked_shapes m.val m.isLt weight
  simpa [shapeTest,m,panel_hits_of_short hits] using checked

theorem five_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    5 ≤ (selected s b k).card := by
  rcases shape_or_six_of_short hits b k with h | h
  · have eq := shapes_five _ h
    rw [panelMask_pop] at eq
    omega
  · omega

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
namespace Xor84ShortBoard
open Xor84Fifteen
private def prototype (j : Nat) : Nat := (if j<14 then (if j<7 then (if j<3 then (if j<1 then 0x30000000000000003 else (if j<2 then 0x500000000000000000000000000000005 else 0x9000000000000000000000000000000000000000000000009)) else (if j<5 then (if j<4 then 0x110011 else 0x10100000101) else (if j<6 then 0x1001000000001001 else 0x2100120000000000120021))) else (if j<10 then (if j<8 then 0x41001400000000000000000000000000140041 else (if j<9 then 0x810018000000000000000000000000000000000000000000180081 else 0x201000001020000010200000201)) else (if j<12 then (if j<11 then 0x4010000010400000000000000000000010400000401 else 0x80100000108000000000000000000000000000000000000010800000801) else (if j<13 then 0x20010000000010021002000000002001 else 0x400100000000100400000000000000001004000000004001)))) else (if j<21 then (if j<17 then (if j<15 then 0x8001000000001008000000000000000000000000000000001008000000008001 else (if j<16 then 0xb000000000000000e000000000000000d0000000000000007 else 0xd000000000000000b000000000000000e0000000000000007)) else (if j<19 then (if j<18 then 0x3100320000000000230013 else 0x301000003020000020300000103) else (if j<20 then 0x30010000000030022003000000001003 else 0x51005400000000000000000000000000450015))) else (if j<24 then (if j<22 then 0x5010000050400000000000000000000040500000105 else (if j<23 then 0x500100000000500400000000000000004005000000001005 else 0x910098000000000000000000000000000000000000000000890019)) else (if j<26 then (if j<25 then 0x90100000908000000000000000000000000000000000000080900000109 else 0x9001000000009008000000000000000000000000000000008009000000001009) else (if j<27 then 0x1011111011010111 else 0x1101101111100111)))))
private def patternId (m : Nat) : Nat := (if m<17033 then (if m<9496 then (if m<6244 then (if m<5506 then (if m<5266 then (if m<5254 then 0x3 else (if m<5258 then 0x21 else 0x25)) else (if m<5282 then 0x27 else (if m<5314 then 0x29 else 0x2b))) else (if m<6182 then (if m<5762 then 0x32 else (if m<6181 then 0x33 else 0x5)) else (if m<6188 then 0x1f else (if m<6196 then 0x3b else 0x3d)))) else (if m<9241 then (if m<6692 then (if m<6308 then 0x46 else (if m<6436 then 0x47 else 0x48)) else (if m<7204 then 0x49 else (if m<7298 then 0x4a else 0x34))) else (if m<9272 then (if m<9242 then 0x8 else (if m<9244 then 0x22 else 0x39)) else (if m<9304 then 0x4f else (if m<9368 then 0x50 else 0x51))))) else (if m<13336 then (if m<10337 then (if m<10309 then (if m<9752 then 0x52 else (if m<10307 then 0x53 else 0x1)) else (if m<10313 then 0x6 else (if m<10321 then 0xa else 0xc))) else (if m<10817 then (if m<10433 then 0xe else (if m<10561 then 0x11 else 0x12)) else (if m<11288 then 0x13 else (if m<11329 then 0x54 else 0x14)))) else (if m<16684 then (if m<14401 then (if m<13442 then 0x55 else (if m<14372 then 0x35 else 0x4b)) else (if m<16681 then 0x15 else (if m<16682 then 0x9 else 0x23))) else (if m<16808 then (if m<16696 then 0x3a else (if m<16744 then 0x4e else 0x58)) else (if m<17027 then 0x59 else (if m<17029 then 0x2 else 0x7)))))) else (if m<33301 then (if m<21634 then (if m<17704 then (if m<17089 then (if m<17041 then 0xb else (if m<17057 then 0xd else 0xf)) else (if m<17192 then 0x10 else (if m<17281 then 0x5a else 0x18))) else (if m<19073 then (if m<18049 then 0x5b else (if m<18728 then 0x19 else 0x5c)) else (if m<20776 then 0x1a else (if m<21121 then 0x5d else 0x1b)))) else (if m<33091 then (if m<25217 then (if m<22564 then 0x36 else (if m<24872 then 0x4c else 0x5e)) else (if m<25624 then 0x1c else (if m<26689 then 0x56 else 0x16))) else (if m<33106 then (if m<33094 then 0x0 else (if m<33098 then 0x20 else 0x24)) else (if m<33122 then 0x26 else (if m<33218 then 0x28 else 0x2a))))) else (if m<37186 then (if m<33556 then (if m<33332 then (if m<33302 then 0x4 else (if m<33308 then 0x1e else 0x38)) else (if m<33364 then 0x3c else (if m<33428 then 0x3e else 0x3f))) else (if m<34324 then (if m<33602 then 0x40 else (if m<34114 then 0x2c else 0x2d)) else (if m<35138 then 0x41 else (if m<35348 then 0x2e else 0x42)))) else (if m<42008 then (if m<38948 then (if m<37396 then 0x2f else (if m<38018 then 0x43 else 0x37)) else (if m<41282 then 0x4d else (if m<41492 then 0x30 else 0x44))) else (if m<49474 then (if m<43073 then 0x57 else (if m<49448 then 0x17 else 0x5f)) else (if m<49684 then 0x31 else (if m<49793 then 0x45 else 0x1d)))))))
private theorem listed : ∀ j : Fin 28, prototype j∈([0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111] : List Nat) := by decide +kernel
private theorem match0 : ∀ i : Fin 256, (prototype 0).testBit i=true → i.val∈sites 0 := by decide +kernel
private theorem match1 : ∀ i : Fin 256, (prototype 1).testBit i=true → i.val∈sites 1 := by decide +kernel
private theorem match2 : ∀ i : Fin 256, (prototype 2).testBit i=true → i.val∈sites 2 := by decide +kernel
private theorem match3 : ∀ i : Fin 256, (prototype 3).testBit i=true → i.val∈sites 3 := by decide +kernel
private theorem match4 : ∀ i : Fin 256, (prototype 4).testBit i=true → i.val∈sites 4 := by decide +kernel
private theorem match5 : ∀ i : Fin 256, (prototype 5).testBit i=true → i.val∈sites 5 := by decide +kernel
private theorem match6 : ∀ i : Fin 256, (prototype 6).testBit i=true → i.val∈sites 6 := by decide +kernel
private theorem match7 : ∀ i : Fin 256, (prototype 7).testBit i=true → i.val∈sites 7 := by decide +kernel
private theorem match8 : ∀ i : Fin 256, (prototype 8).testBit i=true → i.val∈sites 8 := by decide +kernel
private theorem match9 : ∀ i : Fin 256, (prototype 9).testBit i=true → i.val∈sites 9 := by decide +kernel
private theorem match10 : ∀ i : Fin 256, (prototype 10).testBit i=true → i.val∈sites 10 := by decide +kernel
private theorem match11 : ∀ i : Fin 256, (prototype 11).testBit i=true → i.val∈sites 11 := by decide +kernel
private theorem match12 : ∀ i : Fin 256, (prototype 12).testBit i=true → i.val∈sites 12 := by decide +kernel
private theorem match13 : ∀ i : Fin 256, (prototype 13).testBit i=true → i.val∈sites 13 := by decide +kernel
private theorem match14 : ∀ i : Fin 256, (prototype 14).testBit i=true → i.val∈sites 14 := by decide +kernel
private theorem match15 : ∀ i : Fin 256, (prototype 15).testBit i=true → i.val∈sites 15 := by decide +kernel
private theorem match16 : ∀ i : Fin 256, (prototype 16).testBit i=true → i.val∈sites 16 := by decide +kernel
private theorem match17 : ∀ i : Fin 256, (prototype 17).testBit i=true → i.val∈sites 17 := by decide +kernel
private theorem match18 : ∀ i : Fin 256, (prototype 18).testBit i=true → i.val∈sites 18 := by decide +kernel
private theorem match19 : ∀ i : Fin 256, (prototype 19).testBit i=true → i.val∈sites 19 := by decide +kernel
private theorem match20 : ∀ i : Fin 256, (prototype 20).testBit i=true → i.val∈sites 20 := by decide +kernel
private theorem match21 : ∀ i : Fin 256, (prototype 21).testBit i=true → i.val∈sites 21 := by decide +kernel
private theorem match22 : ∀ i : Fin 256, (prototype 22).testBit i=true → i.val∈sites 22 := by decide +kernel
private theorem match23 : ∀ i : Fin 256, (prototype 23).testBit i=true → i.val∈sites 23 := by decide +kernel
private theorem match24 : ∀ i : Fin 256, (prototype 24).testBit i=true → i.val∈sites 24 := by decide +kernel
private theorem match25 : ∀ i : Fin 256, (prototype 25).testBit i=true → i.val∈sites 25 := by decide +kernel
private theorem match26 : ∀ i : Fin 256, (prototype 26).testBit i=true → i.val∈sites 26 := by decide +kernel
private theorem match27 : ∀ i : Fin 256, (prototype 27).testBit i=true → i.val∈sites 27 := by decide +kernel
private theorem matchSites (j : Fin 28) : ∀ i : Fin 256, (prototype j).testBit i=true → i.val∈sites j := by
  fin_cases j
  exact match0
  exact match1
  exact match2
  exact match3
  exact match4
  exact match5
  exact match6
  exact match7
  exact match8
  exact match9
  exact match10
  exact match11
  exact match12
  exact match13
  exact match14
  exact match15
  exact match16
  exact match17
  exact match18
  exact match19
  exact match20
  exact match21
  exact match22
  exact match23
  exact match24
  exact match25
  exact match26
  exact match27
end Xor84ShortBoard
namespace Xor84ShortBoard
open Xor84Fifteen
open Sudoku81 Xor84Incidence Sudoku81.Plain

def keyPair (k : Nat) : Pair := (⟨k/4%4,Nat.mod_lt _ (by decide)⟩,⟨k%4,Nat.mod_lt _ (by decide)⟩)
private theorem pair_index : ∀ j : Fin 16, pairIndex (keyPair j)=j.val := by decide +kernel
private theorem locations : ∀ k j : Fin 16,
    cell (Xor84Fifteen.slot k j) = Sudoku81.slot true (keyPair k) (keyPair j) := by decide +kernel

private def planeCorrect (m : Nat) : Prop :=
  let i:=patternId m
  i<96 ∧ ∀ j : Fin 16, ∀ b : Bool, (plane false b j).testBit i = true → m.testBit j=b
private instance (m : Nat) : Decidable (planeCorrect m) := by unfold planeCorrect; infer_instance
private theorem options_present (m : Nat) (hm : m∈shapes) : planeCorrect m := by
  have f : shapes.all (fun n => decide (planeCorrect n))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp f m hm)

theorem five_fits (s : Finset Cell) (hd : Xor84ShortPanel.Hits s) {k : Nat} (hk : k<15)
    (weight : (selected s true (keyPair k)).card=5) :
    fits (fun p => cell p∈s) k := by
  let m:=(panelMask (selected s true (keyPair k))).val
  have present : m∈shapes := (Xor84ShortPanel.shape_or_six_of_short hd true (keyPair k)).resolve_right (by omega)
  obtain ⟨bound,bits⟩:=options_present m present
  have hheavy : heavy k=false := by simp [heavy]
  refine ⟨patternId m,by simpa [hheavy,count] using bound,?_⟩
  intro j hj sg hb
  rw [hheavy] at hb
  have bit:=bits ⟨j,hj⟩ sg hb
  have xy:=locations ⟨k,by omega⟩ ⟨j,hj⟩
  change cell (Xor84Fifteen.slot k j)=Sudoku81.slot true (keyPair k) (keyPair j) at xy
  have iff := panelMask_bit (selected s true (keyPair k)) (keyPair j)
  rw [pair_index ⟨j,hj⟩] at iff
  change m.testBit j=true ↔ _ at iff
  change (if sg then cell (Xor84Fifteen.slot k j) ∈ s else ¬cell (Xor84Fifteen.slot k j) ∈ s)
  rw [xy]
  cases sg
  · simp only [Bool.false_eq_true,if_false]
    intro hp
    have mem : keyPair j ∈ selected s true (keyPair k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
    simpa [bit] using iff.mpr mem
  · simpa [selected] using iff.mp bit

private theorem all_hits (s : Finset Cell) (hd : Xor84ShortPanel.Hits s) :
    hits (fun p => cell p∈s) := by
  intro j hj t _
  apply Xor84ShortPanel.numerical_hit hd (listed ⟨j,hj⟩) (sites j) _ t
  intro i hi
  exact matchSites ⟨j,hj⟩ ⟨i,hi⟩

private theorem anchoredBits : ∀ i : Fin 512, fixed.testBit i=true →
    let p:=cell (i.val%256)
    p.1=0 ∧ p.2.2.2=0 ∧ canonical.testBit (pairIndex (p.2.1,p.2.2.1))=decide (256≤i.val) := by decide +kernel
private theorem anchor_means (s : Finset Cell)
    (pin : ∀ b c : Q, (0,b,c,0) ∈ s ↔ canonical.testBit (pairIndex (b,c))=true) :
    Excluded (fun p => cell p∈s) fixed := by
  intro i hi h
  obtain ⟨a,d,bit⟩:=anchoredBits ⟨i,hi⟩ h
  let p:=cell (i%256)
  change p.1=0 at a
  change p.2.2.2=0 at d
  change canonical.testBit (pairIndex (p.2.1,p.2.2.1))=decide (256≤i) at bit
  have eq : p=(0,p.2.1,p.2.2.1,0) := Prod.ext a (Prod.ext rfl (Prod.ext rfl d))
  have mem : p∈s ↔ decide (256≤i)=true := by
    calc
      p∈s ↔ (0,p.2.1,p.2.2.1,0)∈s := by rw [←eq]
      _ ↔ _ := (pin _ _).trans (by rw [bit])
  by_cases small : i<256
  · simpa [literal,small,p,Nat.mod_eq_of_lt small,Nat.not_le_of_lt small] using mem
  · have eqm : i%256=i-256 := by omega
    simpa [literal,small,p,eqm,Nat.le_of_not_gt small] using mem

theorem board_inputs (s : Finset Cell) (hd : Xor84ShortPanel.Hits s)
    (weight : ∀ k<15, (selected s true (keyPair k)).card=5)
    (pin : ∀ b c : Q, (0,b,c,0)∈s ↔ canonical.testBit (pairIndex (b,c))=true) :
    ∀ i<11023, Holds (fun p=>cell p∈s) (sourceClause i) :=
  initial_clauses _ (fun k hk=>five_fits s hd hk (weight k hk)) (all_hits s hd) (anchor_means s pin)
end Xor84ShortBoard
end

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Xor84NumberedCuts
private def cutPages (k : Nat) : Nat := (if k<188 then (if k<94 then (if k<47 then (if k<23 then (if k<11 then (if k<5 then (if k<2 then (if k<1 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d0000000000000007 else 0x302000003010000010300000203000000000000000000000000000000000000030100000302000002030000010300000000000000000000000000000000000000000032003100000000001300230000000000000000000000000000000000000000003100320000000000230013) else (if k<3 then 0xe000000000000000b0000000000000007000000000000000d000000000000000000000000000000000000000000000003000000000000000300000000000000000000000000000000300200000000300110030000000020030000000000000000000000000000000030010000000030022003000000001003 else (if k<4 then 0x5010000050400000000000000000000040500000105000000000000000000000000005400510000000000000000000000000015004500000000000000000000000000510054000000000000000000000000004500150000000000000007000000000000000e000000000000000b000000000000000d else 0x500000000000000000000000000000005000000000000000050040000000050010000000000000000100500000000400500000000000000005001000000005004000000000000000040050000000010050000000000000000000005040000050100000000000000000000010500000405))) else (if k<8 then (if k<6 then 0x90800000901000000000000000000000000000000000000010900000809000009010000090800000000000000000000000000000000000008090000010900000000009800910000000000000000000000000000000000000000001900890000000000910098000000000000000000000000000000000000000000890019 else (if k<7 then 0x1300230000000000320031000000000000000900000000000000000000000000000000000000000000000990080000000090010000000000000000000000000000000010090000000080099001000000009008000000000000000000000000000000008009000000001009 else 0x1101101111100111000000000000000000000000000000000000000000000000101111101101011100000000001900890000000000000000000000000000000000000000009800910000000000000000000000000015004500000000000000000000000000540051)) else (if k<9 then 0x2100120000000000120021000000000000000000000000000000000000000000000000000000000011001100000000000000000000000000000000000000000000000001111101111010110000000000000000000000000000000000000000000000001110011111011011 else (if k<10 then 0x1050000040500000000000000000000050400000501000000000000000000000000000000000000010300000203000003020000030100000000008100180000000000000000000000000000000000000000001800810000000000000000000000000041001400000000000000000000000000140041 else 0x10100000101000000000000000000000000000000000000000000000000011111101011110100000000000000000000000000000000000000000000000011101011011111010000010900000809000000000000000000000000000000000000090800000901)))) else (if k<17 then (if k<14 then (if k<12 then 0x10030000000020033002000000003001000008010000010800000000000000000000000000000000000001080000080100000000000000000000040100000104000000000000000000000104000004010000000000000000000000000000000000000201000001020000010200000201 else (if k<13 then 0x20010000000010021002000000002001000000000000000000000000000000000000000000000000100100000000100110090000000080090000000000000000000000000000000090080000000090010000000000000000100500000000400500000000000000005004000000005001 else 0xd0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e80010000000010080000000000000000000000000000000010080000000080010000000000000000400100000000100400000000000000001004000000004001)) else (if k<15 then 0x60400000602000000000000000000000000000000000000020600000406000006020000060400000000000000000000000000000000000004060000020600000000006400620000000000000000000000000000000000000000002600460000000000620064000000000000000000000000000000000000000000460026 else (if k<16 then 0xa200a8000000000000000000000000008a002a000000000000000600000000000000000000000000000000000000000000000660040000000060020000000000000000000000000000000020060000000040066002000000006004000000000000000000000000000000004006000000002006 else 0xa00200000000a0080000000000000000800a00000000200a000000000000000000000a0800000a0200000000000000000000020a0000080a000000000000000000000a0200000a0800000000000000000000080a0000020a00000000000000000000000000a800a2000000000000000000000000002a008a))) else (if k<20 then (if k<18 then 0x120021000000000021001200000000000000000000000000000000000000000023001300000000003100320000000000000000000000000000000a0000000000000000000000000000000a0000000000000000a00800000000a0020000000000000000200a00000000800a else (if k<19 then 0x22022022222002220000000000000000000000000000000000000000000000002022222022020222000000000000000000000000002a008a00000000000000000000000000a800a20000000000260046000000000000000000000000000000000000000000640062 else 0x420024000000000000000000000000000000000000000000240042000000000000000000000000000000000000000000000000000000000022002200000000000000000000000000000000000000000000000002222202222020220000000000000000000000000000000000000000000000002220022222022022)) else (if k<21 then 0x20600000406000000000000000000000000000000000000060400000602000000000000000000000000000000000000010200000201000002010000010200000000000000000000000000000000000002030000010300000301000003020000000000000000000000000082002800000000000000000000000000280082 else (if k<22 then 0x202000002020000000000000000000000000000000000000000000000000222222020222202000000000000000000000000000000000000000000000000222020220222220200000000000000000000020a0000080a000000000000000000000a0800000a02 else 0x10020000000020012001000000001002000000000000000000000000000000002003000000001003300100000000300200000000000000000000080200000208000000000000000000000208000008020000040200000204000000000000000000000000000000000000020400000402))))) else (if k<35 then (if k<29 then (if k<26 then (if k<24 then 0x400200000000200400000000000000000000000000000000200400000000400200000000000000000000000000000000000000000000000020020000000020020000000000000000200a00000000800a0000000000000000a00800000000a0022006000000004006000000000000000000000000000000006004000000006002 else (if k<25 then 0xc0400000c080000080c0000040c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c0000000000000000800200000000200800000000000000002008000000008002 else 0xc000000000000000c00000000000000000000000000000000c00800000000c004400c00000000800c00000000000000000000000000000000c00400000000c008800c00000000400c0000000000000000000000000000000000000c0800000c040000040c0000080c)) else (if k<27 then 0x240042000000000000000000000000000000000000000000420024000000000046002600000000000000000000000000000000000000000062006400000000000000000000000000140041000000000000000000000000004100140000000000000000000000000045001500000000000000000000000000510054 else (if k<28 then 0x4440044444044044000000000000000000000000000000000000000000000000440440444440044400000000000000000000000000000000000000000000000040444440440404440000000000000000000000000000000000000000004c008c0000000000c800c4 else 0x4050000010500000000000000000000050100000504000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000000000000444440444404044))) else (if k<32 then (if k<30 then 0x40c0000080c00000c0800000c04000002040000040200000000000000000000000000000000000004020000020400000406000002060000000000000000000000000000000000000602000006040000000000000000000001040000040100000000000000000000040100000104 else (if k<31 then 0x804000004080000040800000804000000000000000000000000000000000000000000000000000004040000040400000000000000000000000000000000000000000000000004444440404444040000000000000000000000000000000000000000000000004440404404444404 else 0x2004000000004002000000000000000000000000000000004002000000002004400600000000200600000000000000000000000000000000600200000000600400000000000000001004000000004001000000000000000040010000000010040000000000000000400500000000100500000000000000005001000000005004)) else (if k<33 then 0x8900190000000000000000000000000000000000000000009100980000000000000000000000000000000080040000000040084008000000008004000000000000000000000000000000000000000000000000400400000000400400000000000000000000000000000000400c00000000800cc00800000000c004 else (if k<34 then 0x8c004c0000000000c400c80000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a80000000000180081000000000000000000000000000000000000000000810018 else 0x8880088888088088000000000000000000000000000000000000000000000000880880888880088800000000000000000000000000000000000000000000000080888880880808880000000000000000000000000000000000000000004800840000000000840048)))) else (if k<41 then (if k<38 then (if k<36 then 0x10800000801000000000000000000000000000000000000080100000108000008090000010900000000000000000000000000000000000009010000090800000000000000000000000000000000000000000000000000000000008800880000000000000000000000000000000000000000000000000888880888808088 else (if k<37 then 0x408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c08000000000000000000000208000008020000000000000000000008020000020800000000000000000000080a0000020a000000000000000000000a0200000a08 else 0x8009000000001009000000000000000000000000000000009001000000009008000000000000000000000000000000000000000000000000000008080000080800000000000000000000000000000000000000000000000008888880808888080000000000000000000000000000000000000000000000008880808808888808)) else (if k<39 then 0x800c00000000400cc00400000000c00800000000000000002008000000008002000000000000000080020000000020080000000000000000800a00000000200a0000000000000000a00200000000a0081008000000008001000000000000000000000000000000008001000000001008 else (if k<40 then 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d0000000000000007000000000000000000000000000000000000000000000000080080000000080080000000000000000000000000000000040080000000080048004000000004008 else 0x32000000000031001300000000002300000000000000000000000000000000003100000000003200230000000000130000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b0))) else (if k<44 then (if k<42 then 0xe000000000000000b0000000000000007000000000000000d0000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000030200000301000001030000020300000000000000000000000000000000000003010000030200000203000001030 else (if k<43 then 0x5010000050400000000000000000000040500000105000000000000000000540000000000510000000000000000001500000000004500000000000000000051000000000054000000000000000000450000000000150000000000000007000000000000000e000000000000000b000000000000000d0 else 0x980000000000910000000000000000000000000000000000190000000000890091000000000098000000000000000000000000000000000089000000000019000000000000000000000000000000050000000000000000000000000000000500000000000000000000050400000501000000000000000000000105000004050)) else (if k<45 then 0x1300000000002300320000000000310000000000000009000000000000000000000000000000000000000000000009000009080000090100000000000000000000000000000000000001090000080900000901000009080000000000000000000000000000000000000809000001090 else (if k<46 then 0x1101011110111110000000000000000000000000000000000000000000000000101111010111111001900000000008900000000000000000000000000000000009800000000009100000000000000000015000000000045000000000000000000540000000000510 else 0x810000000000180000000000000000000000000000000000180000000000810000000000000000004100000000001400000000000000000014000000000041000000000000000000000000000000000021000000000012001200000000002100000000000000000000000000000000000000000000000000110000000000110)))))) else (if k<70 then (if k<58 then (if k<52 then (if k<49 then (if k<48 then 0x101000001010000010900000809000000000000000000000000000000000000090800000901000000000000000000000105000004050000000000000000000005040000050100000000000000000000000000000000000001030000020300000302000003010 else 0xb000000000000000d0000000000000007000000000000000e0000080100000108000000000000000000000000000000000000010800000801000000000000000000000401000001040000000000000000000001040000040100000000000000000000000000000000000002010000010200000102000002010) else (if k<50 then 0x6020000060400000000000000000000000000000000000004060000020600640000000000620000000000000000000000000000000000260000000000460062000000000064000000000000000000000000000000000046000000000026000000000000000d0000000000000007000000000000000b000000000000000e0 else (if k<51 then 0xa80000000000a20000000000000000002a00000000008a000000000000000000a20000000000a80000000000000000008a00000000002a000000000000000600000000000000000000000000000000000000000000000600000604000006020000000000000000000000000000000000000206000004060 else 0x2300000000001300310000000000320000000000000000000000000000000a0000000000000000000000000000000a000000000000000000000a0800000a0200000000000000000000020a0000080a000000000000000000000a0200000a0800000000000000000000080a0000020a0))) else (if k<55 then (if k<53 then 0x2022220202222220000000000000000002a00000000008a000000000000000000a80000000000a2002600000000004600000000000000000000000000000000006400000000006200000000000000000000000000000000001200000000002100210000000000120 else (if k<54 then 0x82000000000028000000000000000000280000000000820042000000000024000000000000000000000000000000000024000000000042000000000000000000000000000000000000000000000000002200000000002200000000000000000000000000000000000000000000000002202022220222220 else 0x20a0000080a000000000000000000000a0800000a020000020600000406000000000000000000000000000000000000060400000602000000000000000000000000000000000000010200000201000002010000010200000000000000000000000000000000000002030000010300000301000003020)) else (if k<56 then 0xc40000000000c8008c00000000004c0000000000000000000008020000020800000000000000000000020800000802000004020000020400000000000000000000000000000000000002040000040200000000000000000000000000000000000000000000000000000202000002020 else (if k<57 then 0xc000000000000000c0000000000000000000000000000000000000c0800000c040000040c0000080c0000000000000000000000000000000000000c0400000c080000080c0000040c0000000000000000000000000000000000c80000000000c4004c00000000008c0 else 0x240000000000420000000000000000000000000000000000420000000000240046000000000026000000000000000000000000000000000062000000000064000000000000000000140000000000410000000000000000004100000000001400000000000000000045000000000015000000000000000000510000000000540)))) else (if k<64 then (if k<61 then (if k<59 then 0x440000000000440000000000000000000000000000000000000000000000000440404444044444000000000000000000000000000000000000000000000000040444404044444400000000000000000000000000000000004c00000000008c00c80000000000c40 else (if k<60 then 0x406000002060000000000000000000000000000000000000602000006040000000000000000000001040000040100000000000000000000040100000104000000000000000000000405000001050000000000000000000005010000050400000000000000000000000000000000008400000000004800480000000000840 else 0x8040000040800000408000008040000000000000000000000000000000000000000000000000000040400000404000000000000000000000000000000000000040c0000080c00000c0800000c0400000204000004020000000000000000000000000000000000000402000002040)) else (if k<62 then 0x28000000000082000000000000000000820000000000280000000000000000008a00000000002a000000000000000000a20000000000a8001800000000008100000000000000000000000000000000008100000000001800890000000000190000000000000000000000000000000000910000000000980 else (if k<63 then 0x8808088880888880000000000000000000000000000000000000000000000000808888080888888000000000000000000000000000000000048000000000084008400000000004800000000000000000000000000000000008c00000000004c00c40000000000c80 else 0x80a0000020a000000000000000000000a0200000a080000010800000801000000000000000000000000000000000000080100000108000008090000010900000000000000000000000000000000000009010000090800000000000000000000000000000000000000000000000000880000000000880))) else (if k<67 then (if k<65 then 0x808000008080000000000000000000000000000000000000408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c0800000000000000000000020800000802000000000000000000000802000002080 else (if k<66 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d000000000000000700 else 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000003200310000000000130023000000000000000000000000000000000000000000310032000000000023001300)) else (if k<68 then 0x500000000000000000000000000000005000000000000000000000000005400510000000000000000000000000015004500000000000000000000000000510054000000000000000000000000004500150000000000000007000000000000000e000000000000000b000000000000000d00 else (if k<69 then 0x130023000000000032003100000000000000090000000000000000000000000000000000000000000000090000000000980091000000000000000000000000000000000000000000190089000000000091009800000000000000000000000000000000000000000089001900 else 0x210012000000000012002100000000000000000000000000000000000000000000000000000000001100110000000000190089000000000000000000000000000000000000000000980091000000000000000000000000001500450000000000000000000000000054005100))))) else (if k<82 then (if k<76 then (if k<73 then (if k<71 then 0xd0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e0000000000810018000000000000000000000000000000000000000000180081000000000000000000000000004100140000000000000000000000000014004100 else (if k<72 then 0xa200a8000000000000000000000000008a002a00000000000000060000000000000000000000000000000000000000000000060000000000640062000000000000000000000000000000000000000000260046000000000062006400000000000000000000000000000000000000000046002600 else 0x120021000000000021001200000000000000000000000000000000000000000023001300000000003100320000000000000000000000000000000a0000000000000000000000000000000a00000000000000000000000000a800a2000000000000000000000000002a008a00)) else (if k<74 then 0x4200240000000000000000000000000000000000000000002400420000000000000000000000000000000000000000000000000000000000220022000000000000000000000000002a008a00000000000000000000000000a800a2000000000026004600000000000000000000000000000000000000000064006200 else (if k<75 then 0xc000000000000000c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c000000000000000000000000008200280000000000000000000000000028008200 else 0x24004200000000000000000000000000000000000000000042002400000000004600260000000000000000000000000000000000000000006200640000000000000000000000000014004100000000000000000000000000410014000000000000000000000000004500150000000000000000000000000051005400))) else (if k<79 then (if k<77 then 0x890019000000000000000000000000000000000000000000910098000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c400 else (if k<78 then 0x8c004c0000000000c400c80000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a8000000000018008100000000000000000000000000000000000000000081001800 else 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d000000000000000700000000000000000000000000000000000000000000000000000000000880088000000000000000000000000000000000000000000480084000000000084004800)) else (if k<80 then 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000 else (if k<81 then 0xb000000000000000d0000000000000007000000000000000e000000000000000900000000000000000000000000000000000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d000 else 0xc000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a0000000000000006000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e000)))) else (if k<88 then (if k<85 then (if k<83 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d00000000000000070000 else (if k<84 then 0x3002300100000000100320030000000000000000000000000000000000000000300130020000000020031003000000000000000000000000000000000000030200000301000001030000020300000000000000000000000000000000000003010000030200000203000001030000 else 0x50100000504000000000000000000000405000001050000000000000007000000000000000e000000000000000b000000000000000d000000000000000e000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000)) else (if k<86 then 0x5000000000000000000000000000000050000000000000000000000005004500100000000000000000000000010054005000000000000000000000000500150040000000000000000000000004005100500000000000000000000050400000501000000000000000000000105000004050000 else (if k<87 then 0x900890010000000000000000000000000000000000000000100980090000000090019008000000000000000000000000000000000000000080091009000009080000090100000000000000000000000000000000000001090000080900000901000009080000000000000000000000000000000000000809000001090000 else 0x109000008090000000000000000000000000000000000000908000009010000000000000000000001050000040500000000000000000000050400000501000000000000000000000000000000000000010300000203000003020000030100000000000000090000000000000000000000000000000000000000000000090000))) else (if k<91 then (if k<89 then 0x801000001080000000000000000000000000000000000000108000008010000000000000000000004010000010400000000000000000000010400000401000000000000000000000000000000000000020100000102000001020000020100000000000000000000000000000000000000000000000000000101000001010000 else (if k<90 then 0x100110010000000010098009000000000000000000000000000000000000000090089001000000000000000000000000100540050000000000000000000000005004500100000000000000000000000000000000000000001003200300000000300230010000 else 0xb000000000000000d0000000000000007000000000000000e0000000080011008000000000000000000000000000000000000000010088001000000000000000000000000400110040000000000000000000000001004400100000000000000000000000000000000000000002001100200000000100220010000)) else (if k<92 then 0x6002600400000000000000000000000000000000000000004006200600000604000006020000000000000000000000000000000000000206000004060000060200000604000000000000000000000000000000000000040600000206000000000000000d0000000000000007000000000000000b000000000000000e0000 else (if k<93 then 0xa0800000a0200000000000000000000020a0000080a000000000000000000000a0200000a0800000000000000000000080a0000020a000000000000000600000000000000000000000000000000000000000000000600000000600460020000000000000000000000000000000000000000200640060000 else 0x2030000010300000301000003020000000000000000000000000000000a0000000000000000000000000000000a000000000000000000000000a008a002000000000000000000000000200a800a000000000000000000000000a002a008000000000000000000000000800a200a0000))))))) else (if k<141 then (if k<117 then (if k<105 then (if k<99 then (if k<96 then (if k<95 then 0x2020000020200000000000000000000020a0000080a000000000000000000000a0800000a02000002060000040600000000000000000000000000000000000006040000060200000000000000000000000000000000000001020000020100000201000001020000 else 0x1002200100000000200110020000000000000000000000000000000000000000200310030000000030013002000000000000000000000802000002080000000000000000000002080000080200000402000002040000000000000000000000000000000000000204000004020000) else (if k<97 then 0x400220040000000000000000000000000000000000000000200440020000000000000000000000000000000000000000000000000000000020022002000000000000000000000000200a800a000000000000000000000000a008a00200000000200640060000000000000000000000000000000000000000600460020000 else (if k<98 then 0xc004c00800000000800c400c0000000000000000000000000000000000000c0800000c040000040c0000080c0000000000000000000000000000000000000c0400000c080000080c0000040c00000000000000000000000080022008000000000000000000000000200880020000 else 0x1040000040100000000000000000000040100000104000000000000000000000405000001050000000000000000000005010000050400000000000000000000000000000000000000000000000c000000000000000c0000000000000000000000000000000000000000c008c00400000000400c800c0000))) else (if k<102 then (if k<100 then 0x40400000404000000000000000000000000000000000000040c0000080c00000c0800000c04000002040000040200000000000000000000000000000000000004020000020400000406000002060000000000000000000000000000000000000602000006040000 else (if k<101 then 0x400620060000000000000000000000000000000000000000600260040000000000000000000000001004400100000000000000000000000040011004000000000000000000000000400510050000000000000000000000005001500400000000000000000000000000000000000008040000040800000408000008040000 else 0x80044008000000004008800400000000000000000000000000000000000000000000000000000000400440040000000000000000000000000000000000000000400c800c00000000c008c00400000000200440020000000000000000000000000000000000000000400220040000)) else (if k<103 then 0x208000008020000000000000000000008020000020800000000000000000000080a0000020a000000000000000000000a0200000a08000001080000080100000000000000000000000000000000000008010000010800000809000001090000000000000000000000000000000000000901000009080000 else (if k<104 then 0x8009100900000000000000000000000000000000000000009001900800000000000000000000000000000000000000000000000000000808000008080000000000000000000000000000000000000408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c080000 else 0x800c400c00000000c004c0080000000000000000000000002008800200000000000000000000000080022008000000000000000000000000800a200a000000000000000000000000a002a00800000000100880010000000000000000000000000000000000000000800110080000)))) else (if k<111 then (if k<108 then (if k<106 then 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d00000000000000070000000000000000000000000000000000000000000000000000000008008800800000000000000000000000000000000000000004008800400000000800440080000 else (if k<107 then 0x320031000000000013002300000000000000000000000000000000000000000031003200000000002300130000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b00000 else 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000302000003010000010300000203000000000000000000000000000000000000030100000302000002030000010300000)) else (if k<109 then 0x5010000050400000000000000000000040500000105000000000000000000000000005400510000000000000000000000000015004500000000000000000000000000510054000000000000000000000000004500150000000000000007000000000000000e000000000000000b000000000000000d00000 else (if k<110 then 0x98009100000000000000000000000000000000000000000019008900000000009100980000000000000000000000000000000000000000008900190000000000000000000000000000000500000000000000000000000000000005000000000000000000000504000005010000000000000000000001050000040500000 else 0x130023000000000032003100000000000000090000000000000000000000000000000000000000000000090000090800000901000000000000000000000000000000000000010900000809000009010000090800000000000000000000000000000000000008090000010900000))) else (if k<114 then (if k<112 then 0x210012000000000012002100000000000000000000000000000000000000000000000000000000001100110000000000190089000000000000000000000000000000000000000000980091000000000000000000000000001500450000000000000000000000000054005100000 else (if k<113 then 0x105000004050000000000000000000005040000050100000000000000000000000000000000000001030000020300000302000003010000000000810018000000000000000000000000000000000000000000180081000000000000000000000000004100140000000000000000000000000014004100000 else 0x401000001040000000000000000000001040000040100000000000000000000000000000000000002010000010200000102000002010000000000000000000000000000000000000000000000000000010100000101000001090000080900000000000000000000000000000000000009080000090100000)) else (if k<115 then 0x620064000000000000000000000000000000000000000000460026000000000000000d0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e000008010000010800000000000000000000000000000000000001080000080100000 else (if k<116 then 0x600000000000000000000000000000000000000000000000600000604000006020000000000000000000000000000000000000206000004060000060200000604000000000000000000000000000000000000040600000206000000000064006200000000000000000000000000000000000000000026004600000 else 0xa0800000a0200000000000000000000020a0000080a000000000000000000000a0200000a0800000000000000000000080a0000020a00000000000000000000000000a800a2000000000000000000000000002a008a00000000000000000000000000a200a8000000000000000000000000008a002a00000))))) else (if k<129 then (if k<123 then (if k<120 then (if k<118 then 0x260046000000000000000000000000000000000000000000640062000000000000000000000000000000000000000000120021000000000021001200000000000000000000000000000000000000000023001300000000003100320000000000000000000000000000000a0000000000000000000000000000000a00000 else (if k<119 then 0x8200280000000000000000000000000028008200000000004200240000000000000000000000000000000000000000002400420000000000000000000000000000000000000000000000000000000000220022000000000000000000000000002a008a00000000000000000000000000a800a200000 else 0x20a0000080a000000000000000000000a0800000a0200000206000004060000000000000000000000000000000000000604000006020000000000000000000000000000000000000102000002010000020100000102000000000000000000000000000000000000020300000103000003010000030200000)) else (if k<121 then 0xc400c800000000008c004c00000000000000000000080200000208000000000000000000000208000008020000040200000204000000000000000000000000000000000000020400000402000000000000000000000000000000000000000000000000000002020000020200000 else (if k<122 then 0xc000000000000000c0000000000000000000000000000000000000c0800000c040000040c0000080c0000000000000000000000000000000000000c0400000c080000080c0000040c000000000000000000000000000000000000000000c800c400000000004c008c00000 else 0x24004200000000000000000000000000000000000000000042002400000000004600260000000000000000000000000000000000000000006200640000000000000000000000000014004100000000000000000000000000410014000000000000000000000000004500150000000000000000000000000051005400000))) else (if k<126 then (if k<124 then 0x4050000010500000000000000000000050100000504000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c400000 else (if k<125 then 0x40c0000080c00000c0800000c0400000204000004020000000000000000000000000000000000000402000002040000040600000206000000000000000000000000000000000000060200000604000000000000000000000104000004010000000000000000000004010000010400000 else 0x18008100000000000000000000000000000000000000000081001800000000008900190000000000000000000000000000000000000000009100980000000000000000000000000000000000000804000004080000040800000804000000000000000000000000000000000000000000000000000004040000040400000)) else (if k<127 then 0x48008400000000008400480000000000000000000000000000000000000000008c004c0000000000c400c80000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a800000 else (if k<128 then 0x80a0000020a000000000000000000000a0200000a0800000108000008010000000000000000000000000000000000000801000001080000080900000109000000000000000000000000000000000000090100000908000000000000000000000000000000000000000000000000000000000088008800000 else 0x808000008080000000000000000000000000000000000000408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c08000000000000000000000208000008020000000000000000000008020000020800000)))) else (if k<135 then (if k<132 then (if k<130 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d0000000000000007000000 else (if k<131 then 0x5000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d000000000000000e000000000000000b0000000000000007000000000000000d0000000000000000000000000000000000000000000000030000000000000003000000 else 0x6000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e0000000000000009000000000000000000000000000000000000000000000009000000)) else (if k<133 then 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d0000000000000007000000000000000000000000000000000000000000000000c000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a000000 else (if k<134 then 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b0000000 else 0xb000000000000000d0000000000000007000000000000000e000000000000000900000000000000000000000000000000000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d0000000))) else (if k<138 then (if k<136 then 0xc000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a0000000000000006000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e0000000 else (if k<137 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d000000000000000700000000 else 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000003200310000000000130023000000000000000000000000000000000000000000310032000000000023001300000000)) else (if k<139 then 0x500000000000000000000000000000005000000000000000000000000005400510000000000000000000000000015004500000000000000000000000000510054000000000000000000000000004500150000000000000007000000000000000e000000000000000b000000000000000d00000000 else (if k<140 then 0x130023000000000032003100000000000000090000000000000000000000000000000000000000000000090000000000980091000000000000000000000000000000000000000000190089000000000091009800000000000000000000000000000000000000000089001900000000 else 0x210012000000000012002100000000000000000000000000000000000000000000000000000000001100110000000000190089000000000000000000000000000000000000000000980091000000000000000000000000001500450000000000000000000000000054005100000000)))))) else (if k<164 then (if k<152 then (if k<146 then (if k<143 then (if k<142 then 0xd0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e0000000000810018000000000000000000000000000000000000000000180081000000000000000000000000004100140000000000000000000000000014004100000000 else 0xa200a8000000000000000000000000008a002a00000000000000060000000000000000000000000000000000000000000000060000000000640062000000000000000000000000000000000000000000260046000000000062006400000000000000000000000000000000000000000046002600000000) else (if k<144 then 0x120021000000000021001200000000000000000000000000000000000000000023001300000000003100320000000000000000000000000000000a0000000000000000000000000000000a00000000000000000000000000a800a2000000000000000000000000002a008a00000000 else (if k<145 then 0x4200240000000000000000000000000000000000000000002400420000000000000000000000000000000000000000000000000000000000220022000000000000000000000000002a008a00000000000000000000000000a800a2000000000026004600000000000000000000000000000000000000000064006200000000 else 0xc000000000000000c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c000000000000000000000000008200280000000000000000000000000028008200000000))) else (if k<149 then (if k<147 then 0x24004200000000000000000000000000000000000000000042002400000000004600260000000000000000000000000000000000000000006200640000000000000000000000000014004100000000000000000000000000410014000000000000000000000000004500150000000000000000000000000051005400000000 else (if k<148 then 0x890019000000000000000000000000000000000000000000910098000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c400000000 else 0x8c004c0000000000c400c80000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a8000000000018008100000000000000000000000000000000000000000081001800000000)) else (if k<150 then 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d000000000000000700000000000000000000000000000000000000000000000000000000000880088000000000000000000000000000000000000000000480084000000000084004800000000 else (if k<151 then 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000 else 0xb000000000000000d0000000000000007000000000000000e000000000000000900000000000000000000000000000000000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d000000000)))) else (if k<158 then (if k<155 then (if k<153 then 0xc000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a0000000000000006000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e000000000 else (if k<154 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d00000000000000070000000000 else 0xe000000000000000b0000000000000007000000000000000d0000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000320031000000000013002300000000000000000000000000000000000000000031003200000000002300130000000000)) else (if k<156 then 0x500000000000000000000000000000005000000000000000000000000005400510000000000000000000000000015004500000000000000000000000000510054000000000000000000000000004500150000000000000007000000000000000e000000000000000b000000000000000d0000000000 else (if k<157 then 0x13002300000000003200310000000000000009000000000000000000000000000000000000000000000009000000000098009100000000000000000000000000000000000000000019008900000000009100980000000000000000000000000000000000000000008900190000000000 else 0x21001200000000001200210000000000000000000000000000000000000000000000000000000000110011000000000019008900000000000000000000000000000000000000000098009100000000000000000000000000150045000000000000000000000000005400510000000000))) else (if k<161 then (if k<159 then 0xd0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e000000000081001800000000000000000000000000000000000000000018008100000000000000000000000000410014000000000000000000000000001400410000000000 else (if k<160 then 0xa200a8000000000000000000000000008a002a0000000000000006000000000000000000000000000000000000000000000006000000000064006200000000000000000000000000000000000000000026004600000000006200640000000000000000000000000000000000000000004600260000000000 else 0x120021000000000021001200000000000000000000000000000000000000000023001300000000003100320000000000000000000000000000000a0000000000000000000000000000000a00000000000000000000000000a800a2000000000000000000000000002a008a0000000000)) else (if k<162 then 0x4200240000000000000000000000000000000000000000002400420000000000000000000000000000000000000000000000000000000000220022000000000000000000000000002a008a00000000000000000000000000a800a200000000002600460000000000000000000000000000000000000000006400620000000000 else (if k<163 then 0xc000000000000000c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c00000000000000000000000000820028000000000000000000000000002800820000000000 else 0x2400420000000000000000000000000000000000000000004200240000000000460026000000000000000000000000000000000000000000620064000000000000000000000000001400410000000000000000000000000041001400000000000000000000000000450015000000000000000000000000005100540000000000))))) else (if k<176 then (if k<170 then (if k<167 then (if k<165 then 0x890019000000000000000000000000000000000000000000910098000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c40000000000 else (if k<166 then 0x8c004c0000000000c400c80000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a800000000001800810000000000000000000000000000000000000000008100180000000000 else 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d00000000000000070000000000000000000000000000000000000000000000000000000000088008800000000000000000000000000000000000000000048008400000000008400480000000000)) else (if k<168 then 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b00000000000 else (if k<169 then 0xb000000000000000d0000000000000007000000000000000e000000000000000900000000000000000000000000000000000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d00000000000 else 0xc000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a0000000000000006000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e00000000000))) else (if k<173 then (if k<171 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d0000000000000007000000000000 else (if k<172 then 0x5000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d000000000000000e000000000000000b0000000000000007000000000000000d0000000000000000000000000000000000000000000000030000000000000003000000000000 else 0x6000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e0000000000000009000000000000000000000000000000000000000000000009000000000000)) else (if k<174 then 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d0000000000000007000000000000000000000000000000000000000000000000c000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a000000000000 else (if k<175 then 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b0000000000000 else 0xb000000000000000d0000000000000007000000000000000e000000000000000900000000000000000000000000000000000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d0000000000000)))) else (if k<182 then (if k<179 then (if k<177 then 0xc000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a0000000000000006000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e0000000000000 else (if k<178 then 0x7000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000d000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d000000000000000700000000000000 else 0x5000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d000000000000000e000000000000000b0000000000000007000000000000000d000000000000000000000000000000000000000000000003000000000000000300000000000000)) else (if k<180 then 0x6000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e000000000000000b000000000000000d0000000000000007000000000000000e000000000000000900000000000000000000000000000000000000000000000900000000000000 else (if k<181 then 0xd000000000000000b000000000000000e0000000000000007000000000000000b000000000000000e000000000000000d0000000000000007000000000000000000000000000000000000000000000000c000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a00000000000000 else 0xe000000000000000b0000000000000007000000000000000d00000000000000000000000000000000000000000000000300000000000000030000000000000007000000000000000d000000000000000e000000000000000b000000000000000e0000000000000007000000000000000d000000000000000b000000000000000))) else (if k<185 then (if k<183 then 0xb000000000000000d0000000000000007000000000000000e000000000000000900000000000000000000000000000000000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000007000000000000000e000000000000000b000000000000000d000000000000000 else (if k<184 then 0xc000000000000000c0000000000000000000000000000000a0000000000000000000000000000000a0000000000000006000000000000000000000000000000000000000000000006000000000000000d0000000000000007000000000000000b000000000000000e000000000000000 else 0x50400000501000000000000000000000105000004050000000000000000000005010000050400000000000000000000040500000105000000000000000000000000005400510000000000000000000000000015004500000000000000000000000000510054000000000000000000000000004500150000000000000000)) else (if k<186 then 0x91009800000000008900190000000000000000000000000000000500000000000000000000000000000005000000000000000050040000000050010000000000000000100500000000400500000000000000005001000000005004000000000000000040050000000010050000000000000000 else (if k<187 then 0x900100000000900880090000000010090000000000000000000000000000000000000908000009010000010900000809000000000000000000000000000000000000090100000908000008090000010900000000000000000000000000000000000000000098009100000000001900890000000000000000 else 0x19008900000000009800910000000000000000000000000015004500000000000000000000000000540051000000000000000000000000000000000000000000000009000000000000000900000000000000000000000000000000900800000000900110090000000080090000000000000000)))))))) else (if k<282 then (if k<235 then (if k<211 then (if k<199 then (if k<193 then (if k<190 then (if k<189 then 0x1111101111010110000000000000000000000000000000000000000000000001110011111011011000000000000000000000000000000000000000000000000110110111110011100000000000000000000000000000000000000000000000010111110110101110000000000000000 else 0x10500000405000000000000000000000504000005010000000000000000000000000000000000000000008100180000000000180081000000000000000000000000004100140000000000000000000000000014004100000000000000000000000000000000000000000000000000000000001100110000000000000000) else (if k<191 then 0x101000001010000000000000000000000000000000000000000000000000111111010111101000000000000000000000000000000000000000000000000111010110111110100000000000000000000000000000000000001090000080900000908000009010000000000000000 else (if k<192 then 0x100900000000800990080000000090010000000000000000100500000000400500000000000000005004000000005001000000000000000000000000000000000000080100000108000001080000080100000000000000000000040100000104000000000000000000000104000004010000000000000000 else 0x62006400000000004600260000000000000000000000000000000080010000000010081008000000008001000000000000000040010000000010040000000000000000100400000000400100000000000000000000000000000000000000000000000010010000000010010000000000000000))) else (if k<196 then (if k<194 then 0x600200000000600440060000000020060000000000000000000000000000000000000604000006020000020600000406000000000000000000000000000000000000060200000604000004060000020600000000000000000000000000000000000000000064006200000000002600460000000000000000 else (if k<195 then 0xa800a2000000000000000000000000002a008a00000000000000000000000000a200a8000000000000000000000000008a002a000000000000000000000000000000000000000000000006000000000000000600000000000000000000000000000000600400000000600220060000000040060000000000000000 else 0xa00800000000a0020000000000000000200a00000000800a0000000000000000a00200000000a0080000000000000000800a00000000200a000000000000000000000a0800000a0200000000000000000000020a0000080a000000000000000000000a0200000a0800000000000000000000080a0000020a0000000000000000)) else (if k<197 then 0x2022222022020222000000000000000000000000002a008a00000000000000000000000000a800a200000000000000000000000000000000000000000026004600000000006400620000000000000000000000000000000a0000000000000000000000000000000a0000000000000000 else (if k<198 then 0x2200220000000000000000000000000000000000000000000000000222220222202022000000000000000000000000000000000000000000000000222002222202202200000000000000000000000000000000000000000000000022022022222002220000000000000000 else 0x20a0000080a000000000000000000000a0800000a020000000000000000000000000000000000000206000004060000060400000602000000000000000000000000008200280000000000000000000000000028008200000000000000000000000000000000000000000042002400000000002400420000000000000000)))) else (if k<205 then (if k<202 then (if k<200 then 0x4020000020400000204000004020000000000000000000000000000000000000000000000000000020200000202000000000000000000000000000000000000000000000000022222202022220200000000000000000000000000000000000000000000000022202022022222020000000000000000 else (if k<201 then 0x20020000000020020000000000000000200a00000000800a0000000000000000a00800000000a002000000000000000000000000000000002006000000004006600400000000600200000000000000000000080200000208000000000000000000000208000008020000000000000000 else 0x140041000000000000000000000000004100140000000000000000000000000045001500000000000000000000000000510054000000000000000080020000000020080000000000000000200800000000800200000000000000000000000000000000400200000000200420040000000040020000000000000000)) else (if k<203 then 0x44044044444004440000000000000000000000000000000000000000000000004044444044040444000000000000000000000000000000000000000000240042000000000042002400000000000000000000000000000000000000000046002600000000006200640000000000000000 else (if k<204 then 0x40500000105000000000000000000000501000005040000000000000000000000000000000000000000000000000000000000440044000000000000000000000000000000000000000000000000044444044440404400000000000000000000000000000000000000000000000044400444440440440000000000000000 else 0x44404044044444040000000000000000000000000000000000000204000004020000040200000204000000000000000000000000000000000000040600000206000006020000060400000000000000000000010400000401000000000000000000000401000001040000000000000000))) else (if k<208 then (if k<206 then 0x1004000000004001000000000000000040010000000010040000000000000000400500000000100500000000000000005001000000005004000000000000000000000000000000000000000000000000000004040000040400000000000000000000000000000000000000000000000004444440404444040000000000000000 else (if k<207 then 0x89001900000000009100980000000000000000000000000000000000000000000000004004000000004004000000000000000000000000000000002004000000004002400200000000200400000000000000000000000000000000400600000000200660020000000060040000000000000000 else 0x80888880880808880000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a800000000000000000000000000000000000000000018008100000000008100180000000000000000)) else (if k<209 then 0x8800880000000000000000000000000000000000000000000000000888880888808088000000000000000000000000000000000000000000000000888008888808808800000000000000000000000000000000000000000000000088088088888008880000000000000000 else (if k<210 then 0x208000008020000000000000000000008020000020800000000000000000000080a0000020a000000000000000000000a0200000a08000000000000000000000000000000000000010800000801000008010000010800000000000000000000000000000000000008090000010900000901000009080000000000000000 else 0x800900000000100990010000000090080000000000000000000000000000000000000000000000000000080800000808000000000000000000000000000000000000000000000000088888808088880800000000000000000000000000000000000000000000000088808088088888080000000000000000))))) else (if k<223 then (if k<217 then (if k<214 then (if k<212 then 0x800800000000800800000000000000002008000000008002000000000000000080020000000020080000000000000000800a00000000200a0000000000000000a00200000000a00800000000000000000000000000000000100800000000800180010000000010080000000000000000 else (if k<213 then 0x504000005010000000000000000000001050000040500000000000000000000050100000504000000000000000000000405000001050000000000000000005400000000005100000000000000000015000000000045000000000000000000510000000000540000000000000000004500000000001500000000000000000 else 0x90100000908000008090000010900000000000000000000000000000000009800000000009100190000000000890000000000000000000000000000000000910000000000980089000000000019000000000000000000000000000000050000000000000000000000000000000500000000000000000)) else (if k<215 then 0x19000000000089009800000000009100000000000000000015000000000045000000000000000000540000000000510000000000000000000000000000000000000000000000090000000000000009000000000000000000000000000000000000090800000901000001090000080900000000000000000 else (if k<216 then 0x410000000000140000000000000000001400000000004100000000000000000000000000000000000000000000000000110000000000110000000000000000000000000000000000000000000000000110101111011111000000000000000000000000000000000000000000000000010111101011111100000000000000000 else 0x1010000010100000000000000000000000000000000000001090000080900000908000009010000000000000000000001050000040500000000000000000000050400000501000000000000000000000000000000000081000000000018001800000000008100000000000000000))) else (if k<220 then (if k<218 then 0x64000000000062002600000000004600000000000000000000000000000000006200000000006400460000000000260000000000000000000000000000000000000801000001080000010800000801000000000000000000000401000001040000000000000000000001040000040100000000000000000 else (if k<219 then 0xa20000000000a80000000000000000008a00000000002a00000000000000000000000000000000000000000000000600000000000000060000000000000000000000000000000000000604000006020000020600000406000000000000000000000000000000000000060200000604000004060000020600000000000000000 else 0xa0000000000000000000000000000000a000000000000000000000a0800000a0200000000000000000000020a0000080a000000000000000000000a0200000a0800000000000000000000080a0000020a000000000000000000a80000000000a20000000000000000002a00000000008a00000000000000000)) else (if k<221 then 0x22020222202222200000000000000000000000000000000000000000000000002022220202222220000000000000000002a00000000008a000000000000000000a80000000000a2000000000000000000000000000000000026000000000046006400000000006200000000000000000 else (if k<222 then 0x20600000406000006040000060200000000000000000082000000000028000000000000000000280000000000820000000000000000000000000000000000420000000000240024000000000042000000000000000000000000000000000000000000000000002200000000002200000000000000000 else 0x80200000208000000000000000000000208000008020000000000000000000000000000000000000402000002040000020400000402000000000000000000000000000000000000000000000000000002020000020200000000000000000000020a0000080a000000000000000000000a0800000a0200000000000000000)))) else (if k<229 then (if k<226 then (if k<224 then 0x24000000000042004200000000002400000000000000000000000000000000004600000000002600620000000000640000000000000000001400000000004100000000000000000041000000000014000000000000000000450000000000150000000000000000005100000000005400000000000000000 else (if k<225 then 0x405000001050000000000000000000005010000050400000000000000000000000000000000000000000000000000440000000000440000000000000000000000000000000000000000000000000440404444044444000000000000000000000000000000000000000000000000040444404044444400000000000000000 else 0x4040000040400000000000000000000000000000000000002040000040200000402000002040000000000000000000000000000000000000406000002060000060200000604000000000000000000000104000004010000000000000000000004010000010400000000000000000)) else (if k<227 then 0x28000000000082000000000000000000820000000000280000000000000000008a00000000002a000000000000000000a20000000000a80000000000000000000000000000000000180000000000810081000000000018000000000000000000000000000000000089000000000019009100000000009800000000000000000 else (if k<228 then 0x80900000109000009010000090800000000000000000000000000000000000000000000000000880000000000880000000000000000000000000000000000000000000000000880808888088888000000000000000000000000000000000000000000000000080888808088888800000000000000000 else 0x80800000808000000000000000000000208000008020000000000000000000008020000020800000000000000000000080a0000020a000000000000000000000a0200000a08000000000000000000000000000000000000010800000801000008010000010800000000000000000))) else (if k<232 then (if k<230 then 0x9100980000000000890019000000000000000000000000000000050000000000000000000000000000000500000000000000000000000000540051000000000000000000000000001500450000000000000000000000000051005400000000000000000000000000450015000000000000000000 else (if k<231 then 0x1900890000000000980091000000000000000000000000001500450000000000000000000000000054005100000000000000000000000000000000000000000000000900000000000000090000000000000000000000000000000000000000009800910000000000190089000000000000000000 else 0x6200640000000000460026000000000000000000000000000000000000000000810018000000000018008100000000000000000000000000410014000000000000000000000000001400410000000000000000000000000000000000000000000000000000000000110011000000000000000000)) else (if k<233 then 0xa800a2000000000000000000000000002a008a00000000000000000000000000a200a8000000000000000000000000008a002a00000000000000000000000000000000000000000000000600000000000000060000000000000000000000000000000000000000006400620000000000260046000000000000000000 else (if k<234 then 0x220022000000000000000000000000002a008a00000000000000000000000000a800a200000000000000000000000000000000000000000026004600000000006400620000000000000000000000000000000a0000000000000000000000000000000a000000000000000000 else 0x14004100000000000000000000000000410014000000000000000000000000004500150000000000000000000000000051005400000000000000000000000000820028000000000000000000000000002800820000000000000000000000000000000000000000004200240000000000240042000000000000000000)))))) else (if k<258 then (if k<246 then (if k<240 then (if k<237 then (if k<236 then 0x8900190000000000910098000000000000000000000000000000000000000000000000000000000044004400000000000000000000000000000000000000000024004200000000004200240000000000000000000000000000000000000000004600260000000000620064000000000000000000 else 0x8800880000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a80000000000000000000000000000000000000000001800810000000000810018000000000000000000) else (if k<238 then 0xa0000000000000000000000000000000a0000000000000000000000000000000000000000000000060000000000000006000000000000000000000000000000000000000000000009000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000000000 else (if k<239 then 0x500450010000000000000000000000001005400500000000000000000000000050015004000000000000000000000000400510050000000000000000000005040000050100000000000000000000010500000405000000000000000000000501000005040000000000000000000004050000010500000000000000000000 else 0x90019008000000008009100900000000000000000000000000000000000009080000090100000109000008090000000000000000000000000000000000000901000009080000080900000109000000000000000000000000000000050000000000000000000000000000000500000000000000000000))) else (if k<243 then (if k<241 then 0x10900000809000009080000090100000000000000000000010500000405000000000000000000000504000005010000000000000000000000000000000000000000000000090000000000000009000000000000000000000000000000000000000090089001000000001009800900000000000000000000 else (if k<242 then 0x100540050000000000000000000000005004500100000000000000000000000000000000000008010000010800000108000008010000000000000000000004010000010400000000000000000000010400000401000000000000000000000000000000000000000000000000000001010000010100000000000000000000 else 0x80011008000000001008800100000000000000000000000040011004000000000000000000000000100440010000000000000000000000000000000000000000000000000000000010011001000000000000000000000000000000000000000010098009000000009008900100000000000000000000)) else (if k<244 then 0x60046002000000002006400600000000000000000000000000000000000000006002600400000000400620060000000000000000000000000000000000000604000006020000020600000406000000000000000000000000000000000000060200000604000004060000020600000000000000000000 else (if k<245 then 0xa002a008000000000000000000000000800a200a000000000000000000000a0800000a0200000000000000000000020a0000080a000000000000000000000a0200000a0800000000000000000000080a0000020a000000000000000000000000000000000000000000000006000000000000000600000000000000000000 else 0x20a0000080a000000000000000000000a0800000a0200000000000000000000000000000000000002060000040600000604000006020000000000000000000000000000000a0000000000000000000000000000000a000000000000000000000000a008a002000000000000000000000000200a800a00000000000000000000)))) else (if k<252 then (if k<249 then (if k<247 then 0x20064006000000006004600200000000000000000000080200000208000000000000000000000208000008020000000000000000000000000000000000000402000002040000020400000402000000000000000000000000000000000000000000000000000002020000020200000000000000000000 else (if k<248 then 0x800220080000000000000000000000002008800200000000000000000000000000000000000000004002200400000000200440020000000000000000000000000000000000000000000000000000000020022002000000000000000000000000200a800a000000000000000000000000a008a00200000000000000000000 else 0x20400000402000004020000020400000000000000000000000000000000000004060000020600000602000006040000000000000000000001040000040100000000000000000000040100000104000000000000000000000405000001050000000000000000000005010000050400000000000000000000)) else (if k<250 then 0x40062006000000006002600400000000000000000000000010044001000000000000000000000000400110040000000000000000000000004005100500000000000000000000000050015004000000000000000000000000000000000000000000000000000004040000040400000000000000000000 else (if k<251 then 0x10800000801000008010000010800000000000000000000000000000000000008090000010900000901000009080000000000000000000000000000000000000000000000000000000040044004000000000000000000000000000000000000000020044002000000004002200400000000000000000000 else 0x8009100900000000900190080000000000000000000000000000000000000000000000000000080800000808000000000000000000000208000008020000000000000000000008020000020800000000000000000000080a0000020a000000000000000000000a0200000a0800000000000000000000))) else (if k<255 then (if k<253 then 0x800880080000000000000000000000002008800200000000000000000000000080022008000000000000000000000000800a200a000000000000000000000000a002a008000000000000000000000000000000000000000010088001000000008001100800000000000000000000 else (if k<254 then 0x5040000050100000000000000000000010500000405000000000000000000000501000005040000000000000000000004050000010500000000000000000000000000540051000000000000000000000000001500450000000000000000000000000051005400000000000000000000000000450015000000000000000000000 else 0x901000009080000080900000109000000000000000000000000000000000000000000980091000000000019008900000000000000000000000000000000000000000091009800000000008900190000000000000000000000000000000500000000000000000000000000000005000000000000000000000)) else (if k<256 then 0x1900890000000000980091000000000000000000000000001500450000000000000000000000000054005100000000000000000000000000000000000000000000000900000000000000090000000000000000000000000000000000000908000009010000010900000809000000000000000000000 else (if k<257 then 0x1050000040500000000000000000000050400000501000000000000000000000000000000000000000000810018000000000018008100000000000000000000000000410014000000000000000000000000001400410000000000000000000000000000000000000000000000000000000000110011000000000000000000000 else 0x801000001080000010800000801000000000000000000000401000001040000000000000000000001040000040100000000000000000000000000000000000000000000000000000101000001010000000000000000000000000000000000000109000008090000090800000901000000000000000000000))))) else (if k<270 then (if k<264 then (if k<261 then (if k<259 then 0x604000006020000020600000406000000000000000000000000000000000000060200000604000004060000020600000000000000000000000000000000000000000064006200000000002600460000000000000000000000000000000000000000006200640000000000460026000000000000000000000 else (if k<260 then 0xa0200000a0800000000000000000000080a0000020a00000000000000000000000000a800a2000000000000000000000000002a008a00000000000000000000000000a200a8000000000000000000000000008a002a0000000000000000000000000000000000000000000000060000000000000006000000000000000000000 else 0x2a008a00000000000000000000000000a800a200000000000000000000000000000000000000000026004600000000006400620000000000000000000000000000000a0000000000000000000000000000000a000000000000000000000a0800000a0200000000000000000000020a0000080a000000000000000000000)) else (if k<262 then 0x206000004060000060400000602000000000000000000000000008200280000000000000000000000000028008200000000000000000000000000000000000000000042002400000000002400420000000000000000000000000000000000000000000000000000000000220022000000000000000000000 else (if k<263 then 0x80200000208000000000000000000000208000008020000000000000000000000000000000000000402000002040000020400000402000000000000000000000000000000000000000000000000000002020000020200000000000000000000020a0000080a000000000000000000000a0800000a02000000000000000000000 else 0x2400420000000000420024000000000000000000000000000000000000000000460026000000000062006400000000000000000000000000140041000000000000000000000000004100140000000000000000000000000045001500000000000000000000000000510054000000000000000000000))) else (if k<267 then (if k<265 then 0x406000002060000060200000604000000000000000000000104000004010000000000000000000004010000010400000000000000000000040500000105000000000000000000000501000005040000000000000000000000000000000000000000000000000000000000440044000000000000000000000 else (if k<266 then 0x1800810000000000810018000000000000000000000000000000000000000000890019000000000091009800000000000000000000000000000000000000000000000000000404000004040000000000000000000000000000000000000204000004020000040200000204000000000000000000000 else 0x80900000109000009010000090800000000000000000000000000000000000000000000000000000000008800880000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a8000000000000000000000)) else (if k<268 then 0x80800000808000000000000000000000208000008020000000000000000000008020000020800000000000000000000080a0000020a000000000000000000000a0200000a080000000000000000000000000000000000000108000008010000080100000108000000000000000000000 else (if k<269 then 0xa0000000000000000000000000000000a0000000000000000000000000000000000000000000000060000000000000006000000000000000000000000000000000000000000000009000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000000000000 else 0xa0000000000000000000000000000000a00000000000000000000000000000000000000000000000600000000000000060000000000000000000000000000000000000000000000090000000000000009000000000000000000000000000000050000000000000000000000000000000500000000000000000000000)))) else (if k<276 then (if k<273 then (if k<271 then 0x9100980000000000890019000000000000000000000000000000050000000000000000000000000000000500000000000000000000000000540051000000000000000000000000001500450000000000000000000000000051005400000000000000000000000000450015000000000000000000000000 else (if k<272 then 0x1900890000000000980091000000000000000000000000001500450000000000000000000000000054005100000000000000000000000000000000000000000000000900000000000000090000000000000000000000000000000000000000009800910000000000190089000000000000000000000000 else 0x6200640000000000460026000000000000000000000000000000000000000000810018000000000018008100000000000000000000000000410014000000000000000000000000001400410000000000000000000000000000000000000000000000000000000000110011000000000000000000000000)) else (if k<274 then 0xa800a2000000000000000000000000002a008a00000000000000000000000000a200a8000000000000000000000000008a002a00000000000000000000000000000000000000000000000600000000000000060000000000000000000000000000000000000000006400620000000000260046000000000000000000000000 else (if k<275 then 0x220022000000000000000000000000002a008a00000000000000000000000000a800a200000000000000000000000000000000000000000026004600000000006400620000000000000000000000000000000a0000000000000000000000000000000a000000000000000000000000 else 0x14004100000000000000000000000000410014000000000000000000000000004500150000000000000000000000000051005400000000000000000000000000820028000000000000000000000000002800820000000000000000000000000000000000000000004200240000000000240042000000000000000000000000))) else (if k<279 then (if k<277 then 0x8900190000000000910098000000000000000000000000000000000000000000000000000000000044004400000000000000000000000000000000000000000024004200000000004200240000000000000000000000000000000000000000004600260000000000620064000000000000000000000000 else (if k<278 then 0x8800880000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a80000000000000000000000000000000000000000001800810000000000810018000000000000000000000000 else 0xa0000000000000000000000000000000a0000000000000000000000000000000000000000000000060000000000000006000000000000000000000000000000000000000000000009000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000000000000000)) else (if k<280 then 0x910098000000000089001900000000000000000000000000000005000000000000000000000000000000050000000000000000000000000054005100000000000000000000000000150045000000000000000000000000005100540000000000000000000000000045001500000000000000000000000000 else (if k<281 then 0x190089000000000098009100000000000000000000000000150045000000000000000000000000005400510000000000000000000000000000000000000000000000090000000000000009000000000000000000000000000000000000000000980091000000000019008900000000000000000000000000 else 0x620064000000000046002600000000000000000000000000000000000000000081001800000000001800810000000000000000000000000041001400000000000000000000000000140041000000000000000000000000000000000000000000000000000000000011001100000000000000000000000000))))))) else (if k<329 then (if k<305 then (if k<293 then (if k<287 then (if k<284 then (if k<283 then 0xa800a2000000000000000000000000002a008a00000000000000000000000000a200a8000000000000000000000000008a002a0000000000000000000000000000000000000000000000060000000000000006000000000000000000000000000000000000000000640062000000000026004600000000000000000000000000 else 0x220022000000000000000000000000002a008a00000000000000000000000000a800a200000000000000000000000000000000000000000026004600000000006400620000000000000000000000000000000a0000000000000000000000000000000a00000000000000000000000000) else (if k<285 then 0x1400410000000000000000000000000041001400000000000000000000000000450015000000000000000000000000005100540000000000000000000000000082002800000000000000000000000000280082000000000000000000000000000000000000000000420024000000000024004200000000000000000000000000 else (if k<286 then 0x890019000000000091009800000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000002400420000000000420024000000000000000000000000000000000000000000460026000000000062006400000000000000000000000000 else 0x8800880000000000000000000000000028008200000000000000000000000000820028000000000000000000000000008a002a00000000000000000000000000a200a8000000000000000000000000000000000000000000180081000000000081001800000000000000000000000000))) else (if k<290 then (if k<288 then 0xa0000000000000000000000000000000a000000000000000000000000000000000000000000000006000000000000000600000000000000000000000000000000000000000000000900000000000000090000000000000000000000000000000500000000000000000000000000000005000000000000000000000000000 else (if k<289 then 0xa0000000000000000000000000000000a0000000000000000000000000000000000000000000000060000000000000006000000000000000000000000000000000000000000000009000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000000000000000000 else 0xa0000000000000000000000000000000a00000000000000000000000000000000000000000000000600000000000000060000000000000000000000000000000000000000000000090000000000000009000000000000000000000000000000050000000000000000000000000000000500000000000000000000000000000)) else (if k<291 then 0xa0000000000000000000000000000000a000000000000000000000000000000000000000000000006000000000000000600000000000000000000000000000000000000000000000900000000000000090000000000000000000000000000000500000000000000000000000000000005000000000000000000000000000000 else (if k<292 then 0xa0000000000000000000000000000000a0000000000000000000000000000000000000000000000060000000000000006000000000000000000000000000000000000000000000009000000000000000900000000000000000000000000000005000000000000000000000000000000050000000000000000000000000000000 else 0x30200000301000001030000020300000000000000000000000000000000000003010000030200000203000001030000000000000000000000000000000000000000003200310000000000130023000000000000000000000000000000000000000000310032000000000023001300000000000000000000000000000000)))) else (if k<299 then (if k<296 then (if k<294 then 0x130023000000000032003100000000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000030020000000030011003000000002003000000000000000000000000000000003001000000003002200300000000100300000000000000000000000000000000 else (if k<295 then 0x11111011110101100000000000000000000000000000000000000000000000011100111110110110000000000000000000000000000000000000000000000001101101111100111000000000000000000000000000000000000000000000000101111101101011100000000000000000000000000000000 else 0x111010110111110100000000000000000000000000000000000001030000020300000302000003010000000000000000000000000000000000000000002100120000000000120021000000000000000000000000000000000000000000000000000000000011001100000000000000000000000000000000)) else (if k<297 then 0x1003000000002003300200000000300100000000000000000000000000000000000002010000010200000102000002010000000000000000000000000000000000000000000000000000010100000101000000000000000000000000000000000000000000000000011111101011110100000000000000000000000000000000 else (if k<298 then 0x120021000000000021001200000000000000000000000000000000000000000023001300000000003100320000000000000000000000000000000020010000000010021002000000002001000000000000000000000000000000000000000000000000100100000000100100000000000000000000000000000000 else 0x22222022220202200000000000000000000000000000000000000000000000022200222220220220000000000000000000000000000000000000000000000002202202222200222000000000000000000000000000000000000000000000000202222202202022200000000000000000000000000000000))) else (if k<302 then (if k<300 then 0x222020220222220200000000000000000000000000000000000001020000020100000201000001020000000000000000000000000000000000000203000001030000030100000302000000000000000000000000000000000000000000000000000000000022002200000000000000000000000000000000 else (if k<301 then 0x1002000000002001200100000000100200000000000000000000000000000000200300000000100330010000000030020000000000000000000000000000000000000000000000000000020200000202000000000000000000000000000000000000000000000000022222202022220200000000000000000000000000000000 else 0xc0400000c080000080c0000040c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c000000000000000000000000000000000000000000000000200200000000200200000000000000000000000000000000)) else (if k<303 then 0xc000000000000000c00000000000000000000000000000000c00800000000c004400c00000000800c00000000000000000000000000000000c00400000000c008800c00000000400c0000000000000000000000000000000000000c0800000c040000040c0000080c00000000000000000000000000000000 else (if k<304 then 0x4440044444044044000000000000000000000000000000000000000000000000440440444440044400000000000000000000000000000000000000000000000040444440440404440000000000000000000000000000000000000000004c008c0000000000c800c400000000000000000000000000000000 else 0x40c0000080c00000c0800000c0400000000000000000000000000000000000000000084004800000000004800840000000000000000000000000000000000000000000000000000000000440044000000000000000000000000000000000000000000000000044444044440404400000000000000000000000000000000))))) else (if k<317 then (if k<311 then (if k<308 then (if k<306 then 0x80400000408000004080000080400000000000000000000000000000000000000000000000000000404000004040000000000000000000000000000000000000000000000000444444040444404000000000000000000000000000000000000000000000000444040440444440400000000000000000000000000000000 else (if k<307 then 0x8c004c0000000000c400c80000000000000000000000000000000080040000000040084008000000008004000000000000000000000000000000000000000000000000400400000000400400000000000000000000000000000000400c00000000800cc00800000000c00400000000000000000000000000000000 else 0x888008888808808800000000000000000000000000000000000000000000000088088088888008880000000000000000000000000000000000000000000000008088888088080888000000000000000000000000000000000000000000480084000000000084004800000000000000000000000000000000)) else (if k<309 then 0x408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c080000000000000000000000000000000000000000000000000000000000880088000000000000000000000000000000000000000000000000088888088880808800000000000000000000000000000000 else (if k<310 then 0x800c00000000400cc00400000000c00800000000000000000000000000000000000000000000000000000808000008080000000000000000000000000000000000000000000000000888888080888808000000000000000000000000000000000000000000000000888080880888880800000000000000000000000000000000 else 0x320000000000310013000000000023000000000000000000000000000000000031000000000032002300000000001300000000000000000000000000000000000000000000000008008000000008008000000000000000000000000000000004008000000008004800400000000400800000000000000000000000000000000))) else (if k<314 then (if k<312 then 0x130000000000230032000000000031000000000000000000000000000000000000000000000003000000000000000300000000000000000000000000000000000003020000030100000103000002030000000000000000000000000000000000000301000003020000020300000103000000000000000000000000000000000 else (if k<313 then 0x210000000000120012000000000021000000000000000000000000000000000000000000000000001100000000001100000000000000000000000000000000000000000000000001101011110111110000000000000000000000000000000000000000000000000101111010111111000000000000000000000000000000000 else 0x230000000000130031000000000032000000000000000000000000000000000000020100000102000001020000020100000000000000000000000000000000000000000000000000000101000001010000000000000000000000000000000000000103000002030000030200000301000000000000000000000000000000000)) else (if k<315 then 0x22000000000022000000000000000000000000000000000000000000000000022020222202222200000000000000000000000000000000000000000000000002022220202222220000000000000000000000000000000000120000000000210021000000000012000000000000000000000000000000000 else (if k<316 then 0xc40000000000c8008c00000000004c000000000000000000000000000000000000000000000000000002020000020200000000000000000000000000000000000001020000020100000201000001020000000000000000000000000000000000000203000001030000030100000302000000000000000000000000000000000 else 0xc000000000000000c0000000000000000000000000000000000000c0800000c040000040c0000080c0000000000000000000000000000000000000c0400000c080000080c0000040c0000000000000000000000000000000000c80000000000c4004c00000000008c000000000000000000000000000000000)))) else (if k<323 then (if k<320 then (if k<318 then 0x440000000000440000000000000000000000000000000000000000000000000440404444044444000000000000000000000000000000000000000000000000040444404044444400000000000000000000000000000000004c00000000008c00c80000000000c4000000000000000000000000000000000 else (if k<319 then 0x8040000040800000408000008040000000000000000000000000000000000000000000000000000040400000404000000000000000000000000000000000000040c0000080c00000c0800000c040000000000000000000000000000000000840000000000480048000000000084000000000000000000000000000000000 else 0x8808088880888880000000000000000000000000000000000000000000000000808888080888888000000000000000000000000000000000048000000000084008400000000004800000000000000000000000000000000008c00000000004c00c40000000000c8000000000000000000000000000000000)) else (if k<321 then 0x808000008080000000000000000000000000000000000000408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c080000000000000000000000000000000000000000000000000088000000000088000000000000000000000000000000000 else (if k<322 then 0x13002300000000003200310000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000320031000000000013002300000000000000000000000000000000000000000031003200000000002300130000000000000000000000000000000000 else 0x12002100000000002100120000000000000000000000000000000000000000002300130000000000310032000000000000000000000000000000000000000000210012000000000012002100000000000000000000000000000000000000000000000000000000001100110000000000000000000000000000000000))) else (if k<326 then (if k<324 then 0xc000000000000000c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c00000000000000000000000000000000000000000000000000000000002200220000000000000000000000000000000000 else (if k<325 then 0x8c004c0000000000c400c8000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c40000000000000000000000000000000000 else 0xc000000000000000c00000000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000088008800000000000000000000000000000000000000000048008400000000008400480000000000000000000000000000000000)) else (if k<327 then 0x300230010000000010032003000000000000000000000000000000000000000030013002000000002003100300000000000000000000000000000000000003020000030100000103000002030000000000000000000000000000000000000301000003020000020300000103000000000000000000000000000000000000 else (if k<328 then 0x201000001020000010200000201000000000000000000000000000000000000000000000000000001010000010100000000000000000000000000000000000001030000020300000302000003010000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000 else 0x203000001030000030100000302000000000000000000000000000000000000000020011002000000001002200100000000000000000000000000000000000000000000000000000000100110010000000000000000000000000000000000000000100320030000000030023001000000000000000000000000000000000000)))))) else (if k<352 then (if k<340 then (if k<334 then (if k<331 then (if k<330 then 0x100220010000000020011002000000000000000000000000000000000000000020031003000000003001300200000000000000000000000000000000000000000000000000000202000002020000000000000000000000000000000000000102000002010000020100000102000000000000000000000000000000000000 else 0xc004c00800000000800c400c0000000000000000000000000000000000000c0800000c040000040c0000080c0000000000000000000000000000000000000c0400000c080000080c0000040c0000000000000000000000000000000000000000000000000000000020022002000000000000000000000000000000000000) else (if k<332 then 0x40400000404000000000000000000000000000000000000040c0000080c00000c0800000c0400000000000000000000000000000000000000000000000c000000000000000c0000000000000000000000000000000000000000c008c00400000000400c800c000000000000000000000000000000000000 else (if k<333 then 0x80044008000000004008800400000000000000000000000000000000000000000000000000000000400440040000000000000000000000000000000000000000400c800c00000000c008c0040000000000000000000000000000000000000804000004080000040800000804000000000000000000000000000000000000 else 0x800c400c00000000c004c00800000000000000000000000000000000000000000000000000000808000008080000000000000000000000000000000000000408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c08000000000000000000000000000000000000))) else (if k<337 then (if k<335 then 0x32003100000000001300230000000000000000000000000000000000000000003100320000000000230013000000000000000000000000000000000000000000000000000000000800880080000000000000000000000000000000000000000400880040000000080044008000000000000000000000000000000000000 else (if k<336 then 0x13002300000000003200310000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000030200000301000001030000020300000000000000000000000000000000000003010000030200000203000001030000000000000000000000000000000000000 else 0x101000001010000000000000000000000000000000000000103000002030000030200000301000000000000000000000000000000000000000000210012000000000012002100000000000000000000000000000000000000000000000000000000001100110000000000000000000000000000000000000)) else (if k<338 then 0x2200220000000000000000000000000000000000000000001200210000000000210012000000000000000000000000000000000000000000230013000000000031003200000000000000000000000000000000000002010000010200000102000002010000000000000000000000000000000000000 else (if k<339 then 0xc400c800000000008c004c0000000000000000000000000000000000000000000000000000020200000202000000000000000000000000000000000000010200000201000002010000010200000000000000000000000000000000000002030000010300000301000003020000000000000000000000000000000000000 else 0xc000000000000000c0000000000000000000000000000000000000c0800000c040000040c0000080c0000000000000000000000000000000000000c0400000c080000080c0000040c000000000000000000000000000000000000000000c800c400000000004c008c0000000000000000000000000000000000000)))) else (if k<346 then (if k<343 then (if k<341 then 0x40c0000080c00000c0800000c04000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c40000000000000000000000000000000000000 else (if k<342 then 0x48008400000000008400480000000000000000000000000000000000000000008c004c0000000000c400c8000000000000000000000000000000000000080400000408000004080000080400000000000000000000000000000000000000000000000000000404000004040000000000000000000000000000000000000 else 0x808000008080000000000000000000000000000000000000408000008040000080400000408000000000000000000000000000000000000080c0000040c00000c0400000c0800000000000000000000000000000000000000000000000000000000008800880000000000000000000000000000000000000)) else (if k<344 then 0xc000000000000000c0000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000000000c000000000000000c000000000000000000000000000000000000000000000003000000000000000300000000000000000000000000000000000000 else (if k<345 then 0x13002300000000003200310000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000320031000000000013002300000000000000000000000000000000000000000031003200000000002300130000000000000000000000000000000000000000 else 0x12002100000000002100120000000000000000000000000000000000000000002300130000000000310032000000000000000000000000000000000000000000210012000000000012002100000000000000000000000000000000000000000000000000000000001100110000000000000000000000000000000000000000))) else (if k<349 then (if k<347 then 0xc000000000000000c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c00000000000000000000000000000000000000000000000000000000002200220000000000000000000000000000000000000000 else (if k<348 then 0x8c004c0000000000c400c8000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c40000000000000000000000000000000000000000 else 0xc000000000000000c00000000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000000000000000088008800000000000000000000000000000000000000000048008400000000008400480000000000000000000000000000000000000000)) else (if k<350 then 0x1300230000000000320031000000000000000000000000000000000000000000000003000000000000000300000000000000000000000000000000000000000032003100000000001300230000000000000000000000000000000000000000003100320000000000230013000000000000000000000000000000000000000000 else (if k<351 then 0x1200210000000000210012000000000000000000000000000000000000000000230013000000000031003200000000000000000000000000000000000000000021001200000000001200210000000000000000000000000000000000000000000000000000000000110011000000000000000000000000000000000000000000 else 0xc000000000000000c000000000000000000000000000000000000000000c800c400000000004c008c000000000000000000000000000000000000000000c400c800000000008c004c0000000000000000000000000000000000000000000000000000000000220022000000000000000000000000000000000000000000))))) else (if k<364 then (if k<358 then (if k<355 then (if k<353 then 0x8c004c0000000000c400c8000000000000000000000000000000000000000000840048000000000048008400000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000004c008c0000000000c800c4000000000000000000000000000000000000000000 else (if k<354 then 0xc000000000000000c0000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000000000000000000008800880000000000000000000000000000000000000000004800840000000000840048000000000000000000000000000000000000000000 else 0xc000000000000000c0000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000000000c000000000000000c000000000000000000000000000000000000000000000003000000000000000300000000000000000000000000000000000000000000)) else (if k<356 then 0xc000000000000000c0000000000000000000000000000000000000000000000030000000000000003000000000000000000000000000000000000000000000000c000000000000000c00000000000000000000000000000000000000000000000300000000000000030000000000000000000000000000000000000000000000 else (if k<357 then 0x111110111101011000000000000000000000000000000000000000000000000111001111101101100000000000000000000000000000000000000000000000011011011111001110000000000000000000000000000000000000000000000001011111011010111000000000000000000000000000000000000000000000000 else 0x10100000101000000000000000000000000000000000000000000000000011111101011110100000000000000000000000000000000000000000000000011101011011111010000000000000000000000000000000000000000000000000000000000110011000000000000000000000000000000000000000000000000))) else (if k<361 then (if k<359 then 0x2220022222022022000000000000000000000000000000000000000000000000220220222220022200000000000000000000000000000000000000000000000020222220220202220000000000000000000000000000000000000000000000001001000000001001000000000000000000000000000000000000000000000000 else (if k<360 then 0x222222020222202000000000000000000000000000000000000000000000000222020220222220200000000000000000000000000000000000000000000000000000000002200220000000000000000000000000000000000000000000000000222220222202022000000000000000000000000000000000000000000000000 else 0x4404404444400444000000000000000000000000000000000000000000000000404444404404044400000000000000000000000000000000000000000000000020020000000020020000000000000000000000000000000000000000000000000000020200000202000000000000000000000000000000000000000000000000)) else (if k<362 then 0x4440404404444404000000000000000000000000000000000000000000000000000000000044004400000000000000000000000000000000000000000000000004444404444040440000000000000000000000000000000000000000000000004440044444044044000000000000000000000000000000000000000000000000 else (if k<363 then 0x8088888088080888000000000000000000000000000000000000000000000000400400000000400400000000000000000000000000000000000000000000000000000404000004040000000000000000000000000000000000000000000000000444444040444404000000000000000000000000000000000000000000000000 else 0x880088000000000000000000000000000000000000000000000000088888088880808800000000000000000000000000000000000000000000000088800888880880880000000000000000000000000000000000000000000000008808808888800888000000000000000000000000000000000000000000000000)))) else (if k<370 then (if k<367 then (if k<365 then 0x8008000000008008000000000000000000000000000000000000000000000000000008080000080800000000000000000000000000000000000000000000000008888880808888080000000000000000000000000000000000000000000000008880808808888808000000000000000000000000000000000000000000000000 else (if k<366 then 0x101000001010000000000000000000000000000000000000000000000000011000000000011000000000000000000000000000000000000000000000000011010111101111100000000000000000000000000000000000000000000000001011110101111110000000000000000000000000000000000000000000000000 else 0x202000002020000000000000000000000000000000000000000000000000022000000000022000000000000000000000000000000000000000000000000022020222202222200000000000000000000000000000000000000000000000002022220202222220000000000000000000000000000000000000000000000000)) else (if k<368 then 0x404000004040000000000000000000000000000000000000000000000000044000000000044000000000000000000000000000000000000000000000000044040444404444400000000000000000000000000000000000000000000000004044440404444440000000000000000000000000000000000000000000000000 else (if k<369 then 0x808000008080000000000000000000000000000000000000000000000000088000000000088000000000000000000000000000000000000000000000000088080888808888800000000000000000000000000000000000000000000000008088880808888880000000000000000000000000000000000000000000000000 else 0x88008800000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000000000000000000000220022000000000000000000000000000000000000000000000000000000000011001100000000000000000000000000000000000000000000000000))) else (if k<373 then (if k<371 then 0x200220020000000000000000000000000000000000000000000000000000020200000202000000000000000000000000000000000000000000000000000000001001100100000000000000000000000000000000000000000000000000000101000001010000000000000000000000000000000000000000000000000000 else (if k<372 then 0x800880080000000000000000000000000000000000000000000000000000080800000808000000000000000000000000000000000000000000000000000000004004400400000000000000000000000000000000000000000000000000000404000004040000000000000000000000000000000000000000000000000000 else 0x2020000020200000000000000000000000000000000000000000000000000000000002200220000000000000000000000000000000000000000000000000000010100000101000000000000000000000000000000000000000000000000000000000011001100000000000000000000000000000000000000000000000000000)) else (if k<374 then 0x8080000080800000000000000000000000000000000000000000000000000000000008800880000000000000000000000000000000000000000000000000000040400000404000000000000000000000000000000000000000000000000000000000044004400000000000000000000000000000000000000000000000000000 else (if k<375 then 0x88008800000000000000000000000000000000000000000000000000000000004400440000000000000000000000000000000000000000000000000000000000220022000000000000000000000000000000000000000000000000000000000011001100000000000000000000000000000000000000000000000000000000 else 0x8800880000000000000000000000000000000000000000000000000000000000440044000000000000000000000000000000000000000000000000000000000022002200000000000000000000000000000000000000000000000000000000001100110000000000000000000000000000000000000000000000000000000000)))))))))
def cut (i : Nat) := (cutPages (i/4) >>> (256*(i%4))) % (2^256)
private def routePages (k : Nat) : Nat := (if k<47 then (if k<23 then (if k<11 then (if k<5 then (if k<2 then (if k<1 then 0xa80500a8010027810002603300900c802203100780c006000f00 else 0xd806802e094048820803207900c01e002e07700080580ac01502) else (if k<3 then 0x9862c014009002006c23411808a8448210007003000c03409b04 else (if k<4 then 0xa008807205901c016006e05701781c00dc00d00600140321960c else 0x4008c0740bb05d80e80680b705300c414203603b00d40ea03403))) else (if k<8 then (if k<6 then 0x7009406c1b90d600cc35402b01200ec27413509c04a406412701 else (if k<7 then 0xd836c0b4051064015c18e054060014c0e605203901440e204d01 else 0x7016439a0560e481100b615a0a9052c0b014a02a851808605a06)) else (if k<9 then 0x581e02c607a07d83ec0f4066038839c0e80e803b83b008a0530e else (if k<10 then 0x8023c10a06c03987b40ec1ee03c87900f617a0b481c82d40750b else 0xc83e410209506a82581ac09006783001240b204982cc11e0b005)))) else (if k<17 then (if k<14 then (if k<12 then 0x2026032a1920c7023411808504d066c33211608984081300f804 else (if k<13 then 0x9848416a0f505b03d81440b806c02e41b20af07803ac11408904 else 0x983281560a405a86e03520b20d682b814a0ba0dd86d827212c05)) else (if k<15 then 0xc07281aa1cc06283683b61d30a7036429a0d60a003481e40d307 else (if k<16 then 0xa87ac1f01e507d07ec3d80f30b683d82dc0f90b483101a41cb06 else 0x84502a81100a7850022213108784c026010f08203a41e41ea07))) else (if k<20 then (if k<18 then 0xa048826e15709785c02d0107083040c22e1940c8860822e17708 else (if k<19 then 0x4055c38e1540e005442e2147094048c2681b70d304c43421340b else 0x7870031e1b00d8063c3061660b8879c2e81e80bb87982861510e)) else (if k<21 then 0x988cc42423210788c046020f10007043441af0f807883021900e else (if k<22 then 0xc0c5462430210c89e443027810088584ac21512a884049e24010 else 0xc88e04b022f13809b841a20c102886472c3931c5882841220410))))) else (if k<35 then (if k<29 then (if k<26 then (if k<24 then 0x608cc75422b11208d46703291190c8446c27611a89d444423912 else (if k<25 then 0x209486962581a5095468025313989484e424d117089446c3b91d else 0xc8f904d22721b509d46d62781b609144a63ce12c8f344ac3c912)) else (if k<27 then 0x78b005242b21498acc51e2b01580a3c50a26c1398fb44ec3ee13 else (if k<28 then 0x60a145323161898c085302f814c8be450229516a8a585ac29016 else 0x10ae05b02b916c8abc5e02eb1450a245082981ca8e4871c28d14))) else (if k<32 then (if k<30 then 0xa8ee07522b21d68ab854a2b619c8cb056632115a8bd456c2f615 else (if k<31 then 0xa8f3058a2d31a70b6469a2d61a00b485e42d31798b285562a415 else 0xa8fac5f03e51760bcc6da2f61b70be46d22c41690f2c5b03ca16)) else (if k<33 then 0x10cbc6e03621808c4069e3401878cc066030f1820ba45e43ea17 else (if k<34 then 0xf047443af1f80f887023901e78f0071e3b01d80e3c70034119 else 0x8920882e47720090508a8410227910082243120790c086040f20)))) else (if k<41 then (if k<38 then (if k<36 then 0x310c494243423a108886e45721791c08d0407203100c82e49424 else (if k<37 then 0xb9398886451264115c98e45426011448e2447214108c8684b725 else 0x81388902490267930091e4b0258123c906466238939c8e84e823)) else (if k<39 then 0x9450aa85102a79500a2253128794c0a6050f28013049444af27 else (if k<40 then 0xa1488a6e55729795c0ad0507283140ca2e5942c89608a2e57728 else 0x4155cb8e5542e01544ae2547294148ca685b72d314c4b425342b))) else (if k<44 then (if k<42 then 0x79700b1e5b02d8163cb065662b8979cae85e82bb9798a865512e else (if k<43 then 0x9840c9e64030798c0c6060f3001704b445af2f81788b025902e else 0x81b88d026903679b00d1e6b03581a3cd0064131118bcce066230)) else (if k<45 then 0x11cbcee07623809c40e9e7403879cc0e6070f3801b04d446af37 else (if k<46 then 0x1f04f447af3f81f88f027903e79f00f1e7b03d81e3cf0074139 else 0xba25110481943ca0610f081743ba00502c85640aa15502885440)))))) else (if k<70 then (if k<58 then (if k<52 then (if k<49 then (if k<48 then 0xca65931680a402206d23491848aa42100e80340d226d13681a40 else 0xb21d906a87541a21d104483942ca0e10b083742ba0b901a80540) else (if k<50 then 0x5a09107693a49aa4e124e828411a0e91768bb41d20d116e8a141 else (if k<51 then 0xaa50d0b48db46da169090857463a15119a82e412a0d93729aa41 else 0xd219d0e88e843ba39509c8594e6a15938885b4ad252d0b094a42))) else (if k<55 then (if k<53 then 0x2a1b50ec9ee43ca7910f697a4b521d52d68784b1a1e91f68fb43 else (if k<54 then 0x6a21513499b4cca45920489847c22651f288144aa35512c8d644 else 0xa2d51ea8b647b22891708d845ca36515688a442226132a98e44)) else (if k<56 then 0x7236529a8d64a522ad1488b54dc26b515c8a545d26ed36c93949 else (if k<57 then 0xc27951f49fb4f6a3d92dc8f94b2232d1b09ca46aa7151b49db4e else 0xba4a120e90348ba6513049174bba40522895448223a91ea9eb47)))) else (if k<64 then (if k<61 then (if k<59 then 0xba78d2909574e3a55138e928491a4d136e9a149a25d12449374a else (if k<60 then 0xca8614f0a0150b295942aa55500a6893449814c1a59d2e89e84b else 0xca965470a58517283540aa195cb2e2d414a0450c2c55604a1953)) else (if k<62 then 0x6a8b944aa365dcaea9456a2451aace1642a3653b28d54eaa2251 else (if k<63 then 0xcaf914d4a755b5a9e16caa4e52caf354acbc4525a961694a555a else 0xcac59604a9857c2a655f2a8154aab5552cad6542a9b54ecbee53))) else (if k<67 then (if k<65 then 0xaaad95ecaa255c2b61572ad9555aa29508a985caae3951aa8554 else (if k<66 then 0x72b6569aad65a52aad548ab55dc2eb555caa555b2ce5642ab557 else 0x22ba95eabeb57c2f955daaf65b72be56c8acb56c2f295aabc556)) else (if k<68 then 0xbb251904c1763bb005828c54600ae89744b815c0ac89644b0158 else (if k<69 then 0x3b15198ec28611b0d196eca161a31d1844c3762bb0a180ec0360 else 0xbb405a28d54680b289944c81641b19d8e8ce863bb38d890c5766))))) else (if k<82 then (if k<76 then (if k<73 then (if k<71 then 0x1b4d1b6eda169a35d1a44d376abb4a1a0ed0368bb651b04d176b else (if k<72 then 0xb689b44d816c1b59dae8de86bbb78da90d576e3b551b8ed2869 else 0xbe89f44f817c0bc89e44f01780ba89d44e81740b889c44e0170)) else (if k<74 then 0xd444a20d00380d426e13701a808c20202703380940ca02303180 else (if k<75 then 0xd44a606512381d42ee17703a81340c6159005809c62600901b88 else 0xdc36e0b5051860414e0e705283941460e304581640ce34903b89))) else (if k<79 then (if k<77 then 0xdc3ee0f5066838c3b208b0538e4c1120b715a8a9451a08705a86 else (if k<78 then 0x9c4021250b2849c2ce10b06c839c7920f717a8b4c1ca2c707a87 else 0x9c3121530b28d2c2ea3771ac859c4a61090928c6421613519b8c)) else (if k<80 then 0xd47ee3d90f38b4c3121a51cc862c36a3b71d38a0434a1e50d387 else (if k<81 then 0x45462e314389344c634d103888c60222313188243a61e51e587 else 0x4c812425300909c8ce42523290047023071668b8c79a2871518e)))) else (if k<88 then (if k<85 then (if k<83 then 0x2494a681253939c94a4e524591648ce7492299194cb240b2139c else (if k<84 then 0x9cc025252b2949cace50b26c939cf924d32729b649164a73c992 else 0x4b4a5e52d3979cb125532b29d2cab25673299424a4a71928594)) else (if k<86 then 0x4f027013409824ba65e53e59764bce6d32c49694f3258b2d39a else (if k<87 then 0x8d39a887451a6051468e3443a1350c694d403a08d202823431a0 else 0x5546ae3543a9354c6b4d503a88d602a23531a805302907466a3))) else (if k<91 then (if k<89 then 0x5f02f01740b805b02d01640b005702b07566ab8d79aa87551ae else (if k<90 then 0xde4eb24783ac5de2ef075825c02606f235903c0d626f13781ac0 else 0x1e1eb1f78fbc3d619708985bcad650f0b58dbc6de16b08b824c1)) else (if k<92 then 0x263171b59dbce262971759bbcd2621713599bcc2e1930f797acb else (if k<93 then 0x2e9934cba44d22e89344ba04d01e58f287923c8263971f59fbcf else 0x1f58fa87d23e81f18f887c23e026b975c9ac5d626a97549a85d4)))))))
def route (i : Nat) := (routePages (i/16) >>> (13*(i%16))) % (2^13)
def prototype (k : Nat) : Nat := (if k<14 then (if k<7 then (if k<3 then (if k<1 then 0x30000000000000003 else (if k<2 then 0x500000000000000000000000000000005 else 0x9000000000000000000000000000000000000000000000009)) else (if k<5 then (if k<4 then 0x110011 else 0x10100000101) else (if k<6 then 0x1001000000001001 else 0x2100120000000000120021))) else (if k<10 then (if k<8 then 0x41001400000000000000000000000000140041 else (if k<9 then 0x810018000000000000000000000000000000000000000000180081 else 0x201000001020000010200000201)) else (if k<12 then (if k<11 then 0x4010000010400000000000000000000010400000401 else 0x80100000108000000000000000000000000000000000000010800000801) else (if k<13 then 0x20010000000010021002000000002001 else 0x400100000000100400000000000000001004000000004001)))) else (if k<21 then (if k<17 then (if k<15 then 0x8001000000001008000000000000000000000000000000001008000000008001 else (if k<16 then 0xb000000000000000e000000000000000d0000000000000007 else 0xd000000000000000b000000000000000e0000000000000007)) else (if k<19 then (if k<18 then 0x3100320000000000230013 else 0x301000003020000020300000103) else (if k<20 then 0x30010000000030022003000000001003 else 0x51005400000000000000000000000000450015))) else (if k<24 then (if k<22 then 0x5010000050400000000000000000000040500000105 else (if k<23 then 0x500100000000500400000000000000004005000000001005 else 0x910098000000000000000000000000000000000000000000890019)) else (if k<26 then (if k<25 then 0x90100000908000000000000000000000000000000000000080900000109 else 0x9001000000009008000000000000000000000000000000008009000000001009) else (if k<27 then 0x1011111011010111 else 0x1101101111100111)))))
def sites (k : Nat) : List Nat := (if k<14 then (if k<7 then (if k<3 then (if k<1 then [0, 1, 64, 65] else (if k<2 then [0, 2, 128, 130] else [0, 3, 192, 195])) else (if k<5 then (if k<4 then [0, 4, 16, 20] else [0, 8, 32, 40]) else (if k<6 then [0, 12, 48, 60] else [0, 5, 17, 20, 65, 68, 80, 85]))) else (if k<10 then (if k<8 then [0, 6, 18, 20, 130, 132, 144, 150] else (if k<9 then [0, 7, 19, 20, 195, 196, 208, 215] else [0, 9, 33, 40, 65, 72, 96, 105])) else (if k<12 then (if k<11 then [0, 10, 34, 40, 130, 136, 160, 170] else [0, 11, 35, 40, 195, 200, 224, 235]) else (if k<13 then [0, 13, 49, 60, 65, 76, 112, 125] else [0, 14, 50, 60, 130, 140, 176, 190])))) else (if k<21 then (if k<17 then (if k<15 then [0, 15, 51, 60, 195, 204, 240, 255] else (if k<16 then [0, 1, 2, 64, 66, 67, 129, 130, 131, 192, 193, 195] else [0, 1, 2, 65, 66, 67, 128, 129, 131, 192, 194, 195])) else (if k<19 then (if k<18 then [0, 1, 4, 16, 17, 21, 65, 68, 69, 80, 84, 85] else [0, 1, 8, 32, 33, 41, 65, 72, 73, 96, 104, 105]) else (if k<20 then [0, 1, 12, 48, 49, 61, 65, 76, 77, 112, 124, 125] else [0, 2, 4, 16, 18, 22, 130, 132, 134, 144, 148, 150]))) else (if k<24 then (if k<22 then [0, 2, 8, 32, 34, 42, 130, 136, 138, 160, 168, 170] else (if k<23 then [0, 2, 12, 48, 50, 62, 130, 140, 142, 176, 188, 190] else [0, 3, 4, 16, 19, 23, 195, 196, 199, 208, 212, 215])) else (if k<26 then (if k<25 then [0, 3, 8, 32, 35, 43, 195, 200, 203, 224, 232, 235] else [0, 3, 12, 48, 51, 63, 195, 204, 207, 240, 252, 255]) else (if k<27 then [0, 4, 8, 16, 24, 28, 36, 40, 44, 48, 52, 60] else [0, 4, 8, 20, 24, 28, 32, 36, 44, 48, 56, 60])))))

end Xor84NumberedCuts
end

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Xor84NumberedCuts
def sourceMasks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
def packSites : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| packSites xs

private theorem mem_of_bit (xs : List Nat) (i : Nat) (h : (packSites xs).testBit i = true) : i∈xs := by
  induction xs with
  | nil => simp [packSites] at h
  | cons x xs ih =>
    simp only [packSites,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with eq | tail
    · simp [eq]
    · exact List.mem_cons_of_mem _ (ih tail)

private theorem data_checked : (List.range 28).all (fun j =>
    decide (prototype j ∈ sourceMasks) && (prototype j == packSites (sites j)))=true := by decide +kernel

theorem listedSource {j : Nat} (hj : j < 28) : prototype j ∈ sourceMasks := by
  have flag:=List.all_eq_true.mp data_checked j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at flag
  exact flag.1

theorem sourcePoint {j i : Nat} (hj : j < 28) (hb : (prototype j).testBit i=true) : i∈sites j := by
  have flag:=List.all_eq_true.mp data_checked j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at flag
  rw [flag.2] at hb
  exact mem_of_bit _ _ hb

end Xor84NumberedCuts
end

section

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence

def code (k : Nat) : Nat := ([228,180,216,120,156,108] : List Nat)[k%6]!
def action (k : Fin 13) (p : Cell) : Cell :=
  if k.val < 6 then (p.1,fromCode (code k) p.2.1,fromCode (code k) p.2.2.1,p.2.2.2)
  else if k.val < 12 then (fromCode (code k) p.1,p.2.1,p.2.2.1,fromCode (code k) p.2.2.2)
  else (p.2.2.1,p.2.2.2,p.1,p.2.1)

def undo (k : Fin 13) : Fin 13 := ([0,1,2,4,3,5,0,7,8,10,9,11,12] : List (Fin 13))[k.val]!
private theorem inverse0 (p : Cell) : action 0 (action (undo 0) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 228 (fromCode 228 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse1 (p : Cell) : action 1 (action (undo 1) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 180 (fromCode 180 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse2 (p : Cell) : action 2 (action (undo 2) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 216 (fromCode 216 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse3 (p : Cell) : action 3 (action (undo 3) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 120 (fromCode 156 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse4 (p : Cell) : action 4 (action (undo 4) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 156 (fromCode 120 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse5 (p : Cell) : action 5 (action (undo 5) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 108 (fromCode 108 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse6 (p : Cell) : action 6 (action (undo 6) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 228 (x)=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 228 (x)=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse7 (p : Cell) : action 7 (action (undo 7) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 180 (fromCode 180 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse8 (p : Cell) : action 8 (action (undo 8) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 216 (fromCode 216 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse9 (p : Cell) : action 9 (action (undo 9) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 120 (fromCode 156 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse10 (p : Cell) : action 10 (action (undo 10) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 156 (fromCode 120 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse11 (p : Cell) : action 11 (action (undo 11) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 108 (fromCode 108 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse12 (p : Cell) : action 12 (action (undo 12) p)=p := by rfl
theorem inverse (k : Fin 13) : ∀ p : Cell, action k (action (undo k) p)=p := by
  fin_cases k
  exact inverse0
  exact inverse1
  exact inverse2
  exact inverse3
  exact inverse4
  exact inverse5
  exact inverse6
  exact inverse7
  exact inverse8
  exact inverse9
  exact inverse10
  exact inverse11
  exact inverse12

theorem linear (k : Fin 13) (p t : Cell) :
    action k (shift p t) = shift (action k p) (action k t) := by
  have lin : ∀ i : Fin 13, ∀ a b : Q,
      fromCode (code i) (xor4 a b) = xor4 (fromCode (code i) a) (fromCode (code i) b) := by decide +kernel
  by_cases a : k.val < 6
  · simp [action,a,shift,lin]
  by_cases b : k.val < 12 <;> simp [action,a,b,shift,lin]

theorem associativity (p t u : Cell) : shift p (shift t u) = shift (shift p t) u := by
  have a : ∀ x y z : Q, xor4 x (xor4 y z) = xor4 (xor4 x y) z := by decide +kernel
  simp [shift,a]

theorem undoShift (p q : Cell) : shift (shift p q) q = p := by
  have h : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
  simp [shift,h]

structure Transfer where
  target : Nat
  sourceIndex : Nat
  offset : Cell
deriving Inhabited

def validTable (k : Fin 13) (rows : List Transfer) :=
  (rows.all fun r => decide (r.sourceIndex < 28) &&
    (Xor84NumberedCuts.sites r.sourceIndex).all fun i => r.target.testBit (idx (action k (shift (cell i) r.offset)))) &&
  Xor84NumberedCuts.sourceMasks.all (fun m => rows.any (fun r => r.target == m))


end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table0 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check0 : validTable 0 table0 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table1 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,5,(0,3,3,0)⟩,⟨0x1001000000001001,4,(0,2,2,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,12,(1,3,3,1)⟩,⟨0x4010000010400000000000000000000010400000401,13,(2,3,3,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,14,(3,3,3,3)⟩,⟨0x20010000000010021002000000002001,9,(1,2,2,1)⟩,⟨0x400100000000100400000000000000001004000000004001,10,(2,2,2,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,11,(3,2,2,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,19,(1,3,3,0)⟩,⟨0x30010000000030022003000000001003,18,(1,2,2,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,22,(2,3,3,0)⟩,⟨0x500100000000500400000000000000004005000000001005,21,(2,2,2,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,25,(3,3,3,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,24,(3,2,2,0)⟩,⟨0x1011111011010111,27,(0,3,3,0)⟩,⟨0x1101101111100111,26,(0,3,0,0)⟩]
theorem check1 : validTable 1 table1 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table2 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,4,(0,2,2,0)⟩,⟨0x10100000101,3,(0,1,1,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,9,(1,2,2,1)⟩,⟨0x41001400000000000000000000000000140041,10,(2,2,2,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,11,(3,2,2,3)⟩,⟨0x201000001020000010200000201,6,(1,1,1,1)⟩,⟨0x4010000010400000000000000000000010400000401,7,(2,1,1,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,8,(3,1,1,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,18,(1,2,2,0)⟩,⟨0x301000003020000020300000103,17,(1,1,1,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,21,(2,2,2,0)⟩,⟨0x5010000050400000000000000000000040500000105,20,(2,1,1,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,24,(3,2,2,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,23,(3,1,1,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,27,(0,3,2,0)⟩,⟨0x1101101111100111,26,(0,3,1,0)⟩]
theorem check2 : validTable 2 table2 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table3 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,5,(0,3,3,0)⟩,⟨0x10100000101,3,(0,1,1,0)⟩,⟨0x1001000000001001,4,(0,2,2,0)⟩,⟨0x2100120000000000120021,12,(1,3,3,1)⟩,⟨0x41001400000000000000000000000000140041,13,(2,3,3,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,14,(3,3,3,3)⟩,⟨0x201000001020000010200000201,6,(1,1,1,1)⟩,⟨0x4010000010400000000000000000000010400000401,7,(2,1,1,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,8,(3,1,1,3)⟩,⟨0x20010000000010021002000000002001,9,(1,2,2,1)⟩,⟨0x400100000000100400000000000000001004000000004001,10,(2,2,2,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,11,(3,2,2,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,19,(1,3,3,0)⟩,⟨0x301000003020000020300000103,17,(1,1,1,0)⟩,⟨0x30010000000030022003000000001003,18,(1,2,2,0)⟩,⟨0x51005400000000000000000000000000450015,22,(2,3,3,0)⟩,⟨0x5010000050400000000000000000000040500000105,20,(2,1,1,0)⟩,⟨0x500100000000500400000000000000004005000000001005,21,(2,2,2,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,25,(3,3,3,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,23,(3,1,1,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,24,(3,2,2,0)⟩,⟨0x1011111011010111,26,(0,3,0,0)⟩,⟨0x1101101111100111,27,(0,3,3,0)⟩]
theorem check3 : validTable 3 table3 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table4 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,4,(0,2,2,0)⟩,⟨0x10100000101,5,(0,3,3,0)⟩,⟨0x1001000000001001,3,(0,1,1,0)⟩,⟨0x2100120000000000120021,9,(1,2,2,1)⟩,⟨0x41001400000000000000000000000000140041,10,(2,2,2,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,11,(3,2,2,3)⟩,⟨0x201000001020000010200000201,12,(1,3,3,1)⟩,⟨0x4010000010400000000000000000000010400000401,13,(2,3,3,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,14,(3,3,3,3)⟩,⟨0x20010000000010021002000000002001,6,(1,1,1,1)⟩,⟨0x400100000000100400000000000000001004000000004001,7,(2,1,1,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,8,(3,1,1,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,18,(1,2,2,0)⟩,⟨0x301000003020000020300000103,19,(1,3,3,0)⟩,⟨0x30010000000030022003000000001003,17,(1,1,1,0)⟩,⟨0x51005400000000000000000000000000450015,21,(2,2,2,0)⟩,⟨0x5010000050400000000000000000000040500000105,22,(2,3,3,0)⟩,⟨0x500100000000500400000000000000004005000000001005,20,(2,1,1,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,24,(3,2,2,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,25,(3,3,3,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,23,(3,1,1,0)⟩,⟨0x1011111011010111,26,(0,3,3,0)⟩,⟨0x1101101111100111,27,(0,3,0,0)⟩]
theorem check4 : validTable 4 table4 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table5 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,5,(0,3,3,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,3,(0,1,1,0)⟩,⟨0x2100120000000000120021,12,(1,3,3,1)⟩,⟨0x41001400000000000000000000000000140041,13,(2,3,3,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,14,(3,3,3,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,6,(1,1,1,1)⟩,⟨0x400100000000100400000000000000001004000000004001,7,(2,1,1,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,8,(3,1,1,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,19,(1,3,3,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,17,(1,1,1,0)⟩,⟨0x51005400000000000000000000000000450015,22,(2,3,3,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,20,(2,1,1,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,25,(3,3,3,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,23,(3,1,1,0)⟩,⟨0x1011111011010111,27,(0,3,0,0)⟩,⟨0x1101101111100111,26,(0,3,3,0)⟩]
theorem check5 : validTable 5 table5 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table6 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check6 : validTable 6 table6 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table7 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,2,(3,0,0,3)⟩,⟨0x9000000000000000000000000000000000000000000000009,1,(2,0,0,2)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,8,(3,1,1,3)⟩,⟨0x810018000000000000000000000000000000000000000000180081,7,(2,1,1,2)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,11,(3,2,2,3)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,10,(2,2,2,2)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,14,(3,3,3,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,13,(2,3,3,2)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,3)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,0)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,23,(3,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,24,(3,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,25,(3,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,20,(2,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,21,(2,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,22,(2,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check7 : validTable 7 table7 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table8 : List Transfer := [⟨0x30000000000000003,1,(2,0,0,2)⟩,⟨0x500000000000000000000000000000005,0,(1,0,0,1)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,7,(2,1,1,2)⟩,⟨0x41001400000000000000000000000000140041,6,(1,1,1,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,10,(2,2,2,2)⟩,⟨0x4010000010400000000000000000000010400000401,9,(1,2,2,1)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,13,(2,3,3,2)⟩,⟨0x400100000000100400000000000000001004000000004001,12,(1,3,3,1)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,2)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,1)⟩,⟨0x3100320000000000230013,20,(2,1,1,0)⟩,⟨0x301000003020000020300000103,21,(2,2,2,0)⟩,⟨0x30010000000030022003000000001003,22,(2,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,17,(1,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,18,(1,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,19,(1,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check8 : validTable 8 table8 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table9 : List Transfer := [⟨0x30000000000000003,2,(3,0,0,3)⟩,⟨0x500000000000000000000000000000005,0,(1,0,0,1)⟩,⟨0x9000000000000000000000000000000000000000000000009,1,(2,0,0,2)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,8,(3,1,1,3)⟩,⟨0x41001400000000000000000000000000140041,6,(1,1,1,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,7,(2,1,1,2)⟩,⟨0x201000001020000010200000201,11,(3,2,2,3)⟩,⟨0x4010000010400000000000000000000010400000401,9,(1,2,2,1)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,10,(2,2,2,2)⟩,⟨0x20010000000010021002000000002001,14,(3,3,3,3)⟩,⟨0x400100000000100400000000000000001004000000004001,12,(1,3,3,1)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,13,(2,3,3,2)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,3)⟩,⟨0x3100320000000000230013,23,(3,1,1,0)⟩,⟨0x301000003020000020300000103,24,(3,2,2,0)⟩,⟨0x30010000000030022003000000001003,25,(3,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,17,(1,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,18,(1,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,19,(1,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,20,(2,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,21,(2,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,22,(2,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check9 : validTable 9 table9 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table10 : List Transfer := [⟨0x30000000000000003,1,(2,0,0,2)⟩,⟨0x500000000000000000000000000000005,2,(3,0,0,3)⟩,⟨0x9000000000000000000000000000000000000000000000009,0,(1,0,0,1)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,7,(2,1,1,2)⟩,⟨0x41001400000000000000000000000000140041,8,(3,1,1,3)⟩,⟨0x810018000000000000000000000000000000000000000000180081,6,(1,1,1,1)⟩,⟨0x201000001020000010200000201,10,(2,2,2,2)⟩,⟨0x4010000010400000000000000000000010400000401,11,(3,2,2,3)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,9,(1,2,2,1)⟩,⟨0x20010000000010021002000000002001,13,(2,3,3,2)⟩,⟨0x400100000000100400000000000000001004000000004001,14,(3,3,3,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,12,(1,3,3,1)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,3)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,0)⟩,⟨0x3100320000000000230013,20,(2,1,1,0)⟩,⟨0x301000003020000020300000103,21,(2,2,2,0)⟩,⟨0x30010000000030022003000000001003,22,(2,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,23,(3,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,24,(3,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,25,(3,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,17,(1,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,18,(1,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,19,(1,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check10 : validTable 10 table10 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table11 : List Transfer := [⟨0x30000000000000003,2,(3,0,0,3)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,0,(1,0,0,1)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,8,(3,1,1,3)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,6,(1,1,1,1)⟩,⟨0x201000001020000010200000201,11,(3,2,2,3)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,9,(1,2,2,1)⟩,⟨0x20010000000010021002000000002001,14,(3,3,3,3)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,12,(1,3,3,1)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,3)⟩,⟨0x3100320000000000230013,23,(3,1,1,0)⟩,⟨0x301000003020000020300000103,24,(3,2,2,0)⟩,⟨0x30010000000030022003000000001003,25,(3,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,17,(1,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,18,(1,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,19,(1,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check11 : validTable 11 table11 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table12 : List Transfer := [⟨0x30000000000000003,3,(0,1,1,0)⟩,⟨0x500000000000000000000000000000005,4,(0,2,2,0)⟩,⟨0x9000000000000000000000000000000000000000000000009,5,(0,3,3,0)⟩,⟨0x110011,0,(1,0,0,1)⟩,⟨0x10100000101,1,(2,0,0,2)⟩,⟨0x1001000000001001,2,(3,0,0,3)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,9,(1,2,2,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,12,(1,3,3,1)⟩,⟨0x201000001020000010200000201,7,(2,1,1,2)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,13,(2,3,3,2)⟩,⟨0x20010000000010021002000000002001,8,(3,1,1,3)⟩,⟨0x400100000000100400000000000000001004000000004001,11,(3,2,2,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,27,(0,3,3,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,26,(0,3,3,0)⟩,⟨0x3100320000000000230013,17,(1,1,1,1)⟩,⟨0x301000003020000020300000103,20,(2,1,1,2)⟩,⟨0x30010000000030022003000000001003,23,(3,1,1,3)⟩,⟨0x51005400000000000000000000000000450015,18,(1,2,2,1)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,2)⟩,⟨0x500100000000500400000000000000004005000000001005,24,(3,2,2,3)⟩,⟨0x910098000000000000000000000000000000000000000000890019,19,(1,3,3,1)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,22,(2,3,3,2)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,3)⟩,⟨0x1011111011010111,16,(3,0,0,3)⟩,⟨0x1101101111100111,15,(3,0,0,3)⟩]
theorem check12 : validTable 12 table12 = true := by decide +kernel

end Xor84ShortPanel
end

section
set_option maxHeartbeats 0
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
private def table (k : Fin 13) : List Transfer := ([table0,table1,table2,table3,table4,table5,table6,table7,table8,table9,table10,table11,table12])[k.val]!
private theorem checked (k : Fin 13) : validTable k (table k) = true := by
  fin_cases k
  exact check0
  exact check1
  exact check2
  exact check3
  exact check4
  exact check5
  exact check6
  exact check7
  exact check8
  exact check9
  exact check10
  exact check11
  exact check12


theorem hits_after_relabelling {s : Finset Cell} (hits : Hits s) (k : Fin 13) (offset : Cell)
    (f : Cell ↪ Cell) (coordinates : ∀ p, f p = shift (action k p) offset) : Hits (s.map f) := by
  intro m hm t
  have valid := checked k
  unfold validTable at valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨proof,coverage⟩ := valid
  obtain ⟨r,hr,rt⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage m hm)
  have name : r.target = m := beq_iff_eq.mp rt
  have pair:=List.all_eq_true.mp proof r hr
  simp only [Bool.and_eq_true] at pair
  obtain ⟨source,points⟩ := pair
  let pre := action (undo k) (shift offset t)
  have bound : r.sourceIndex<28 := of_decide_eq_true source
  obtain ⟨p,hp,mark⟩ := hits (Xor84NumberedCuts.prototype r.sourceIndex) (Xor84NumberedCuts.listedSource bound) (shift pre r.offset)
  let x := shift p (shift pre r.offset)
  have member : idx x ∈ Xor84NumberedCuts.sites r.sourceIndex := Xor84NumberedCuts.sourcePoint bound mark
  have good := List.all_eq_true.mp points (idx x) member
  rw [roundtrip] at good
  have back : shift x r.offset = shift p pre := by
    change shift (shift p (shift pre r.offset)) r.offset = shift p pre
    rw [associativity,undoShift]
  rw [back,linear] at good
  change r.target.testBit (idx (shift (action k p) (action k (action (undo k) (shift offset t))))) = true at good
  rw [inverse,name] at good
  refine ⟨f p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  rw [coordinates,←associativity]
  exact good

end Xor84ShortPanel
end

section
namespace Sudoku81

theorem outer_counts_unchanged (s : Finset Cell) (u v : Q ≃ Q) (k : Pair) :
    (selected (s.map (moveCell u v).toEmbedding) true k).card = (selected s true k).card := by
  have sets : selected (s.map (moveCell u v).toEmbedding) true k =
      (selected s true k).map (u.prodCongr v).toEmbedding := by
    ext t
    rcases t with ⟨b,c⟩
    simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv]
    rfl
  rw [sets,Finset.card_map]

theorem normalize_five (s : Finset Cell) (hd : Determines grid s)
    (k : Pair) (five : (selected s true k).card=5) :
    ∃ t : Finset Cell, Determines grid t ∧ t.card=s.card ∧
      (∀ j, (selected t true j).card=(selected s true j).card) ∧
      ∀ b c : Q, (k.1,b,c,k.2) ∈ t ↔ canonical.testBit (pairIndex (b,c))=true := by
  let localSet := selected s true k
  have shape : (panelMask localSet).val ∈ shapes :=
    (shape_or_six hd true k).resolve_right (by omega)
  obtain ⟨move,hm,he⟩ := moves_cover _ shape
  obtain ⟨hr,hc,hw,comm,bits⟩ := moves_valid move hm
  let u := Equiv.ofBijective (fromCode move.rows) hr
  let v := Equiv.ofBijective (fromCode move.cols) hc
  let w := Equiv.ofBijective (fromCode move.digits) hw
  refine ⟨s.map (moveCell u v).toEmbedding, determines_move hd u v w comm,
    Finset.card_map _, outer_counts_unchanged s u v, ?_⟩
  intro b c
  obtain ⟨i,rfl⟩ := u.surjective b
  obtain ⟨j,rfl⟩ := v.surjective c
  have eq := bits i j
  rw [he] at eq
  rw [Finset.mem_map_equiv]
  change (k.1,u.symm (u i),v.symm (v j),k.2) ∈ s ↔ _
  rw [u.symm_apply_apply,v.symm_apply_apply]
  change (k.1,i,j,k.2) ∈ s ↔ canonical.testBit (pairIndex (fromCode move.rows i,fromCode move.cols j))=true
  rw [←eq]
  simpa [localSet,selected,slot] using (panelMask_bit localSet (i,j)).symm

end Sudoku81
end

section

set_option maxHeartbeats 0
set_option Elab.async false

namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence

private def HasLinearPart (m : Move) : Prop := ∃ i : Fin 6, ∀ b : Q,
  fromCode m.rows b = xor4 (fromCode (code i) b) (fromCode m.rows 0) ∧
  fromCode m.cols b = xor4 (fromCode (code i) b) (fromCode m.cols 0)
private instance (m : Move) : Decidable (HasLinearPart m) := by unfold HasLinearPart; infer_instance
private theorem affine_parts (m : Move) (hm : m ∈ moves) : HasLinearPart m := by
  have checked : moves.all (fun x => decide (HasLinearPart x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked m hm)

theorem normalize_five_of_short (s : Finset Cell) (hs : Hits s) (k : Pair)
    (five : (selected s true k).card = 5) :
    ∃ t : Finset Cell, Hits t ∧ t.card = s.card ∧
      (∀ j, (selected t true j).card = (selected s true j).card) ∧
      ∀ b c : Q, (k.1,b,c,k.2) ∈ t ↔ canonical.testBit (pairIndex (b,c)) = true := by
  let localSet := selected s true k
  have shape : (panelMask localSet).val ∈ shapes := (shape_or_six_of_short hs true k).resolve_right (by omega)
  obtain ⟨m,hm,he⟩ := moves_cover _ shape
  obtain ⟨hr,hc,_,_,bits⟩ := moves_valid m hm
  let u := Equiv.ofBijective (fromCode m.rows) hr
  let v := Equiv.ofBijective (fromCode m.cols) hc
  have preserves : Hits (s.map (moveCell u v).toEmbedding) := by
    obtain ⟨i,h⟩ := affine_parts m hm
    let act : Fin 13 := ⟨i.val,by have := i.isLt; omega⟩
    apply hits_after_relabelling hs act (0,fromCode m.rows 0,fromCode m.cols 0,0)
    rintro ⟨a,b,c,d⟩
    change (a,fromCode m.rows b,fromCode m.cols c,d) =
      shift (action act (a,b,c,d)) (0,fromCode m.rows 0,fromCode m.cols 0,0)
    have small : act.val < 6 := i.isLt
    have zero : ∀ x : Q, xor4 x 0 = x := by decide +kernel
    simp only [action,if_pos small,shift,zero]
    exact Prod.ext rfl (Prod.ext (h b).1 (Prod.ext (h c).2 rfl))
  refine ⟨s.map (moveCell u v).toEmbedding,preserves,Finset.card_map _,outer_counts_unchanged s u v,?_⟩
  intro b c
  obtain ⟨i,rfl⟩ := u.surjective b
  obtain ⟨j,rfl⟩ := v.surjective c
  have eq := bits i j
  rw [he] at eq
  rw [Finset.mem_map_equiv]
  change (k.1,u.symm (u i),v.symm (v j),k.2) ∈ s ↔ _
  rw [u.symm_apply_apply,v.symm_apply_apply]
  change (k.1,i,j,k.2) ∈ s ↔ canonical.testBit (pairIndex (fromCode m.rows i,fromCode m.cols j)) = true
  rw [←eq]
  simpa [localSet,selected,slot] using (panelMask_bit localSet (i,j)).symm

end Xor84ShortPanel
end

namespace Xor84ShortCaseTransfer
open Sudoku81 Sudoku81.Plain Xor84ShortPanel Xor84Incidence Xor84Fifteen
private theorem xor_inv : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
private def translateQ (b : Q) : Q ≃ Q where
  toFun := fun a=>xor4 a b
  invFun := fun a=>xor4 a b
  left_inv := fun a=>xor_inv a b
  right_inv := fun a=>xor_inv a b
private def outerCell (u v : Q ≃ Q) : Cell ≃ Cell where
  toFun := fun (a,b,c,d)=>(u a,b,c,v d)
  invFun := fun (a,b,c,d)=>(u.symm a,b,c,v.symm d)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp
private theorem comp : ∀ x y a d : Q, (translateQ (xor4 x y)) (xor4 a d)=
    xor4 ((translateQ x) a) ((translateQ y) d) := by decide +kernel
private theorem to_corner : ∀ x : Q, (translateQ (xor4 x 3)) x=3 := by decide +kernel

theorem corner_short {s : Finset Cell} (hd : Hits s) (e : Pair)
    (regular : ∀ j : Pair, j≠e → (selected s true j).card=5) :
    ∃ t : Finset Cell, Hits t ∧
      (∀ j : Pair, j≠(3,3) → (selected t true j).card=5) ∧
      (∀ b c : Q, (0,b,c,0)∈t ↔ canonical.testBit (pairIndex (b,c))=true) := by
  let u:=translateQ (xor4 e.1 3)
  let v:=translateQ (xor4 e.2 3)
  let t:=s.map (outerCell u v).toEmbedding
  have ht : Hits t := by
    apply hits_after_relabelling hd 0 (xor4 e.1 3,0,0,xor4 e.2 3)
    rintro ⟨a,b,c,d⟩
    have ident : ∀ p : Cell, action 0 p=p := by decide +kernel
    rw [ident]
    change (xor4 a (xor4 e.1 3),b,c,xor4 d (xor4 e.2 3))=
      (xor4 a (xor4 e.1 3),xor4 b 0,xor4 c 0,xor4 d (xor4 e.2 3))
    have z : ∀ x : Q, xor4 x 0=x := by decide +kernel
    simp only [z]
  have newWeight (j : Pair) (hj : j≠(3,3)) : (selected t true j).card=5 := by
    let k : Pair := (u.symm j.1,v.symm j.2)
    have diff : k≠e := by
      intro he
      have ha := congrArg (fun z : Pair=>u z.1) he
      have hb := congrArg (fun z : Pair=>v z.2) he
      change u (u.symm j.1)=u e.1 at ha
      change v (v.symm j.2)=v e.2 at hb
      rw [u.apply_symm_apply,to_corner] at ha
      rw [v.apply_symm_apply,to_corner] at hb
      exact hj (Prod.ext ha hb)
    have same : selected t true j=selected s true k := by
      ext z
      rcases z with ⟨b,c⟩
      simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,t,Finset.mem_map_equiv]
      rfl
    rw [same]
    exact regular k diff
  obtain ⟨t',unique,_,sizes,pin⟩:=normalize_five_of_short t ht (0,0) (newWeight (0,0) (by decide))
  exact ⟨t',unique,fun j hj=>(sizes j).trans (newWeight j hj),pin⟩

private theorem base_eq (i : Nat) (hi : i<11023) : Xor84Case.get i=sourceClause i := by
  unfold Xor84Case.get sourceClause
  rw [if_pos (show i<122880 by omega),if_pos (show i<61440 by omega),
    if_pos (show i<28672 by omega),if_pos (show i<12288 by omega)]


theorem obstruction (certificate : ∀ truth : Nat → Prop, (∀ i < 11023, sudoku16_xor_fifteen_panel_clause_satisfied truth i) → False) :
    let xor4 := fun (a b : Fin 4) => (⟨(a.val ^^^ b.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let shift := fun t p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) => (xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let short : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
    ∀ e : Fin 4 × Fin 4, ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4),
      (∀ k : Fin 4 × Fin 4, k≠e →
        (Finset.univ.filter (fun t : Fin 4 × Fin 4 => (k.1,t.1,t.2,k.2) ∈ s)).card=5) →
      ¬ (∀ m ∈ short, ∀ t : (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ p ∈ s, m.testBit (index (shift t p))=true) := by
  dsimp only
  intro e s regular
  change ¬Hits s
  intro hit
  obtain ⟨t,ht,weights,pin⟩:=corner_short hit e regular
  apply certificate (fun p=>Xor84Incidence.cell p∈t)
  have localInputs:=Xor84ShortBoard.board_inputs t ht (fun k hk=>weights (Xor84ShortBoard.keyPair k) (by
    have h : ∀ j : Fin 15,Xor84ShortBoard.keyPair j≠(3,3) := by decide +kernel
    exact h ⟨k,hk⟩)) pin
  intro i hi
  change Holds _ (Xor84Case.get i)
  rw [base_eq i hi]
  exact localInputs i hi
end Xor84ShortCaseTransfer
theorem solution :
    let xor4 := fun (a b : Fin 4) => (⟨(a.val ^^^ b.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let shift := fun t p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) => (xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let short : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
    ∀ e : Fin 4 × Fin 4, ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4),
      (∀ k : Fin 4 × Fin 4, k≠e →
        (Finset.univ.filter (fun t : Fin 4 × Fin 4 => (k.1,t.1,t.2,k.2) ∈ s)).card=5) →
      ¬ (∀ m ∈ short, ∀ t : (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ p ∈ s, m.testBit (index (shift t p))=true) := Xor84ShortCaseTransfer.obstruction sudoku16_xor_fifteen_panel_initial_constraints_are_inconsistent
