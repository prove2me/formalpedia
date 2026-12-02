-- Prove2me | solution 1 for sudoku16_xor_85_displayed_clues_hit_every_alternative
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T20:07:12.569953+00:00
-- url     : https://prove2.me/submissions/48a096e0-7219-4a81-a3a7-9a1390fb548a

import Theorems.hex_f6.hex_8e.Thm_sudoku16_xor_85_witness_rup_9377_13631
import Theorems.hex_fb.hex_07.Thm_sudoku16_xor_85_witness_rup_13632_14541
import Theorems.hex_6a.hex_2b.Thm_sudoku16_xor_85_witness_rup_14542_15332
import Theorems.hex_eb.hex_c5.Thm_sudoku16_xor_85_witness_rup_15333_16151
import Theorems.hex_f8.hex_0b.Thm_sudoku16_xor_85_witness_rup_16152_17717
import Theorems.hex_7d.hex_5c.Thm_sudoku16_xor_85_witness_rup_17718_18657
import Theorems.hex_4e.hex_79.Thm_sudoku16_xor_85_witness_rup_18658_19358
import Theorems.hex_61.hex_7a.Thm_sudoku16_xor_85_witness_rup_19359_20048
import Theorems.hex_30.hex_60.Thm_sudoku16_xor_85_witness_rup_20049_21068
import Theorems.hex_fb.hex_4b.Thm_sudoku16_xor_85_witness_rup_21069_21891
import Theorems.hex_0e.hex_18.Thm_sudoku16_xor_85_witness_rup_21892_22668
import Theorems.hex_42.hex_4a.Thm_sudoku16_xor_85_witness_rup_22669_23461
import Theorems.hex_dc.hex_11.Thm_sudoku16_xor_85_witness_rup_23462_24362
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.BitIndices
import Definitions.hex_74.hex_72.Def_sudoku16_xor_85_witness_clause_model
set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Xor85Sudoku
abbrev Pair := Fin 4 × Fin 4
abbrev Cell := Fin 4 × Fin 4 × Fin 4 × Fin 4
def xor4 (x y : Fin 4) : Fin 4 := ⟨(x.val ^^^ y.val)%4,Nat.mod_lt _ (by decide)⟩
def grid : Cell → Pair := fun (a,b,c,d) => (xor4 a d,xor4 b c)
def valid (g : Cell → Pair) :=
  (∀ a b c d c' d', g (a,b,c,d)=g (a,b,c',d') → c=c' ∧ d=d') ∧
  (∀ a b c d a' b', g (a,b,c,d)=g (a',b',c,d) → a=a' ∧ b=b') ∧
  (∀ a b c d b' d', g (a,b,c,d)=g (a,b',c,d') → b=b' ∧ d=d')
def key (s : Pair) : Nat := 4*s.1.val+s.2.val
def pairOf (n : Nat) : Pair :=
  (⟨(n/4)%4,Nat.mod_lt _ (by decide)⟩,⟨n%4,Nat.mod_lt _ (by decide)⟩)
def number (p : Cell) : Nat := 64*p.1.val+16*p.2.1.val+4*p.2.2.1.val+p.2.2.2.val
def cellOf (n : Nat) : Cell :=
  ((pairOf (n/16)).1,(pairOf (n/16)).2,(pairOf n).1,(pairOf n).2)
theorem key_lt : ∀ s : Pair, key s < 16 := by decide +kernel
theorem number_lt : ∀ p : Cell, number p < 256 := by decide +kernel
theorem pair_key : ∀ s : Pair, pairOf (key s)=s := by decide +kernel
theorem cell_number : ∀ p : Cell, cellOf (number p)=p := by decide +kernel
def slot (h : Nat) (j : Pair) : Cell :=
  let t:=pairOf h
  if h<16 then (t.1,t.2,j.1,j.2)
  else if h<32 then (j.1,j.2,t.1,t.2)
  else (t.1,j.1,t.2,j.2)
theorem houseInjective {g : Cell → Pair} (hg : valid g) (h : Nat) :
    Function.Injective (fun j => g (slot h j)) := by
  intro j k eq
  by_cases r : h<16
  · simp only [slot,if_pos r] at eq
    obtain ⟨a,b⟩ := hg.1 _ _ _ _ _ _ eq
    exact Prod.ext a b
  · by_cases c : h<32
    · simp only [slot,if_neg r,if_pos c] at eq
      obtain ⟨a,b⟩ := hg.2.1 _ _ _ _ _ _ eq
      exact Prod.ext a b
    · simp only [slot,if_neg r,if_neg c] at eq
      obtain ⟨a,b⟩ := hg.2.2 _ _ _ _ _ _ eq
      exact Prod.ext a b
def atom (g : Cell → Pair) (x : Nat) := g (cellOf (x/16))=pairOf (x%16)
def entry (p : Nat) (s : Pair) := 16*p+key s
theorem entry_atom (g : Cell → Pair) (p : Nat) (s : Pair) :
    atom g (entry p s) ↔ g (cellOf p)=s := by
  have lt:=key_lt s
  have a : (16*p+key s)/16=p := by omega
  have b : (16*p+key s)%16=key s := by omega
  simp only [atom,entry,a,b,pair_key]
def item (h : Nat) (j : Pair) :=
  if h<256 then entry h j
  else entry (number (slot ((h-256)/16) j)) (pairOf (h%16))
theorem item_bound (h : Nat) (j : Pair) : item h j<4096 := by
  unfold item entry
  split
  next hh => have := key_lt j; omega
  next => have := number_lt (slot ((h-256)/16) j); have := key_lt (pairOf (h%16)); omega
theorem exists_item {g : Cell → Pair} (hg : valid g) (h : Nat) : ∃ j, atom g (item h j) := by
  by_cases hh : h<256
  · refine ⟨g (cellOf h),?_⟩
    simpa only [item,if_pos hh,entry_atom]
  · obtain ⟨j,hj⟩ := Finite.surjective_of_injective (houseInjective hg ((h-256)/16)) (pairOf (h%16))
    exact ⟨j,by simpa only [item,if_neg hh,entry_atom,cell_number] using hj⟩
theorem unique_item {g : Cell → Pair} (hg : valid g) (h : Nat) (j k : Pair)
    (a : atom g (item h j)) (b : atom g (item h k)) : j=k := by
  by_cases hh : h<256
  · simp only [item,if_pos hh,entry_atom] at a b
    exact a.symm.trans b
  · simp only [item,if_neg hh,entry_atom,cell_number] at a b
    exact houseInjective hg ((h-256)/16) (a.trans b.symm)
def bits : List Nat → Nat
  | [] => 0
  | x::xs => 1 <<< x ||| bits xs
theorem present (xs : List Nat) (i : Nat) : (bits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons a xs ih =>
    simp only [bits,Nat.testBit_or,Bool.or_eq_true,List.mem_cons,← ih]
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨_,_⟩|k)
      · exact Or.inl (by omega)
      · exact Or.inr k
    · rintro (rfl|k)
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr k
end Xor85Sudoku


namespace Xor85Sudoku
open Witness85
structure Certified (s : Finset Cell) where
  mask : Nat
  holds : ∀ g, valid g → g ≠ grid → (∀ p ∈ s, g p = grid p) → Holds (atom g) mask

private theorem posLit {g : Cell → Pair} {a : Nat} (h : a<4096) (t : atom g a) : literal (atom g) a := by
  simpa only [literal,if_pos h] using t
private theorem negLit {g : Cell → Pair} {a : Nat} (t : ¬atom g a) : literal (atom g) (4096+a) := by
  simpa only [literal,if_neg (show ¬4096+a<4096 by omega),Nat.add_sub_cancel_left] using t
def groupCode (h : Nat) := bits ((List.range 16).map (fun n => item h (pairOf n)))
def posClause (s : Finset Cell) (h : Nat) : Certified s where
  mask := groupCode h
  holds := by
    intro g hg _ _
    obtain ⟨j,hj⟩:=exists_item hg h
    have bound:=item_bound h j
    refine ⟨item h j,by omega, (present _ _).mpr ?_,posLit bound hj⟩
    exact List.mem_map.mpr ⟨key j,List.mem_range.mpr (key_lt j), by rw [pair_key]⟩
def negClause (s : Finset Cell) (h : Nat) (a b : Pair) (ne : a ≠ b) : Certified s where
  mask := bits [4096+item h a,4096+item h b]
  holds := by
    intro g hg _ _
    have ba:=item_bound h a
    have bb:=item_bound h b
    by_cases q : atom g (item h a)
    · refine ⟨4096+item h b,by omega,(present _ _).mpr (by simp),negLit ?_⟩
      intro hb
      exact ne (unique_item hg h a b q hb)
    · exact ⟨4096+item h a,by omega,(present _ _).mpr (by simp),negLit q⟩
def givenClause (s : Finset Cell) (p : Nat) (bound : p < 256) (hp : cellOf p ∈ s) : Certified s where
  mask := bits [entry p (grid (cellOf p))]
  holds := by
    intro g _ _ agree
    have t:=key_lt (grid (cellOf p))
    have lim : entry p (grid (cellOf p)) < 4096 := by unfold entry; omega
    exact ⟨_,by omega,(present _ _).mpr (by simp),posLit lim ((entry_atom _ _ _).mpr (agree _ hp))⟩
def diffClause (s : Finset Cell) : Certified s where
  mask := bits ((List.range 256).map (fun p => 4096+entry p (grid (cellOf p))))
  holds := by
    intro g _ ne _
    obtain ⟨p,hp⟩ : ∃ p, g p ≠ grid p := by
      by_contra! same
      exact ne (funext same)
    have small:=number_lt p
    have k:=key_lt (grid p)
    have lim : entry (number p) (grid p)<4096 := by unfold entry; omega
    refine ⟨4096+entry (number p) (grid p),by omega,(present _ _).mpr ?_,negLit ?_⟩
    · exact List.mem_map.mpr ⟨number p,List.mem_range.mpr small,by rw [cell_number]⟩
    · simpa only [entry_atom,cell_number] using hp
def route (s : Finset Cell) (z : Nat) : Certified s :=
  if z<262144 then
    let a:=pairOf ((z/16)%16)
    let b:=pairOf (z%16)
    if ne : a≠b then negClause s (z/256) a b ne else posClause s 0
  else if z<263168 then posClause s (z-262144)
  else if z<263424 then
    let p:=z-263168
    if hh : p<256 then
      if hp : cellOf p ∈ s then givenClause s p hh hp else posClause s 0
    else posClause s 0
  else diffClause s
end Xor85Sudoku
namespace Xor85Sudoku
open Witness85
private def given : Finset Cell := ([(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,0,2,2),(0,0,3,3),(0,1,0,2),(0,1,1,3),(0,1,2,1),(0,1,2,3),(0,1,3,0),(0,2,0,1),(0,2,0,3),(0,2,1,0),(0,2,1,2),(0,2,2,0),(0,2,3,0),(0,3,0,0),(0,3,1,2),(0,3,2,0),(0,3,2,3),(0,3,3,1),(0,3,3,2),(1,0,0,2),(1,0,1,2),(1,0,2,0),(1,0,2,2),(1,0,3,1),(1,0,3,3),(1,1,0,0),(1,1,0,3),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,3,2),(1,2,0,1),(1,2,1,0),(1,2,2,3),(1,2,3,2),(1,2,3,3),(1,3,0,2),(1,3,1,1),(1,3,1,3),(1,3,2,1),(1,3,3,0),(2,0,0,0),(2,0,1,0),(2,0,1,2),(2,0,1,3),(2,0,2,1),(2,0,3,0),(2,1,0,1),(2,1,1,0),(2,1,2,2),(2,1,3,2),(2,1,3,3),(2,2,0,0),(2,2,1,1),(2,2,2,2),(2,2,2,3),(2,2,3,1),(2,3,0,2),(2,3,0,3),(2,3,1,3),(2,3,2,0),(2,3,3,1),(3,0,0,3),(3,0,1,0),(3,0,1,1),(3,0,2,3),(3,0,3,2),(3,1,0,3),(3,1,1,2),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,2,0,2),(3,2,1,3),(3,2,2,0),(3,2,2,1),(3,2,3,2),(3,3,0,0),(3,3,0,1),(3,3,1,0),(3,3,2,2),(3,3,3,3)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).toFinset
private def r0n24 (k : Nat) : Nat := (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then 0x800230004200074000d800190002e0004c00088000d000120001c0002 else (if k < 2 then 0x8004b0008a00104001f8003d00076000d400188002d00056000a40013 else 0x8006f000d6001a4003380065000c60017c002e8005b000ae001540029)) else (if k < 4 then 0x800990012e0023c0045800890010e0020c00408007f000f2001d40039 else (if k < 5 then 0x800c10017e002ec005c800b70016a002cc0057800a90014a0028c004e else 0x800e7001c600384006d800d9001aa003440067800cd001960031c0062))) else (if k < 9 then (if k < 7 then 0x8010b0020e004140081800ff001fa003ec007b800f5001e2003b40074 else (if k < 8 then 0x8012f0025a004ac009380125002420047c008e8011b0022e004540088 else 0x801510029e0053400a4801470028a0050c009d801390026e004cc0098)) else (if k < 10 then 0x80177002ea005cc00b68016b002d20058c00b08015f002ba0056400a9 else (if k < 11 then 0x801990032a0064c00c88018f0031a0061400c180181002fe005f400bc else 0x801bd0036e006d400d8801af00356006a400d2801a3003420067c00cd)))) else (if k < 18 then (if k < 15 then (if k < 13 then 0x801df003b60076400eb801d50039a0072c00e4801c7003860070400df else (if k < 14 then 0x80203003fa007ec00fc801f7003e6007c400f7801ed003d60079c00f2 else 0x802270044600884010e802190042e0084c01088020f0041a0081c0102)) else (if k < 16 then 0x8024f004960092401228023d00476008dc011a802310045a008ac0114 else (if k < 17 then 0x80273004de009b4013580265004c20097c012d80259004aa0094c0128 else 0x802930052200a3c0145802890050a00a0c01408027f004fa009e4013b))) else (if k < 21 then (if k < 19 then 0x802bf0057600adc015a802b10055a00aa40153802a50054600a7c014a else (if k < 20 then 0x802e7005c200b7c016e802d9005ae00b540166802cb0059200b1c0161 else 0x803070060a00c04017e802fb005f200bdc0179802f1005de00bb40175)) else (if k < 22 then 0x8032f0065600ca40191803210063e00c6c018c803150061e00c340184 else (if k < 23 then 0x8034f0069a00d2c01a3803450068600cfc019e803390066e00cd40199 else 0x80375006e200dac01b480365006c600d8401ae80359006ae00d4c01a8)))))
private def r24n48 (k : Nat) : Nat := (if k < 36 then (if k < 30 then (if k < 27 then (if k < 25 then 0x803970072a00e4401c68038b0071200e1c01c18037f006fa00dec01bb else (if k < 26 then 0x803b90076600ec401d7803ad0075600e9c01d2803a10073e00e7401cc else 0x803dd007b600f5c01ea803d30079e00f2401e2803c30078200efc01dd)) else (if k < 28 then 0x803fb007f200fd401f9803f1007de00fb401f4803e7007ca00f8c01ef else (if k < 29 then 0x804230084201074020d804190082e0104c02078040d00812010140201 else 0x804450088601104021f8043d00872010d40219804310085e010ac0213))) else (if k < 33 then (if k < 31 then 0x8046b008d20119c02328045d008b60115c022a804510089e0112c0224 else (if k < 32 then 0x8048d009160122402428048300902011fc023d80479008ee011d40238 else 0x804b70096a012c40257804ad009520129c02518049f009320125c024a)) else (if k < 34 then 0x804dd009a6013440267804cd009960131c0262804c10097a012ec025c else (if k < 35 then 0x80505009fa013ec027b804f3009e2013bc0274804e5009c601384026f else 0x8052900a4e01484028f8051d00a360145c028a8051100a16014240283)))) else (if k < 42 then (if k < 39 then (if k < 37 then 0x8054f00a9a0152402a28054300a7e014ec029c8053500a66014b40295 else (if k < 38 then 0x8056f00ada015ac02b38056300ac20157c02ad8055900aae0154c02a8 else 0x8059300b220163c02c68058b00b0e0160402be8057900aee015d402b9)) else (if k < 40 then 0x805b300b62016bc02d6805ab00b4a0168c02d08059f00b360166402ca else (if k < 41 then 0x805df00bb20175c02ea805d300b9a0172402e3805c300b82016fc02de else 0x8060500c06017f402fc805f500be2017bc02f5805e900bce0179402f1))) else (if k < 45 then (if k < 43 then 0x8062900c4a0188c03108061f00c3601864030b8061500c220183c0305 else (if k < 44 then 0x8065300ca20193403258064900c8e01914031e8063300c62018bc0316 else 0x8067b00cf2019d403398066f00cda019ac03338066100cba01964032b)) else (if k < 46 then 0x806a300d3a01a6c034b8069500d2201a3c03448068700d0601a04033e else (if k < 47 then 0x806cb00d9201b1c035f806bd00d6e01acc0358806ad00d5601aa40353 else 0x806ef00dda01bac0372806e300dc201b7c036d806d900dae01b540369)))))
private def r0n48 (k : Nat) : Nat := (if k < 24 then r0n24 k else r24n48 k)
private def r48n72 (k : Nat) : Nat := (if k < 60 then (if k < 54 then (if k < 51 then (if k < 49 then 0x8071700e2601c3403858070900e0a01c0c0380806ff00df201bd40378 else (if k < 50 then 0x8073b00e7201cdc039a8072f00e5201c9c03928072100e3e01c74038c else 0x8075f00eb601d6403ab8075500ea201d3c03a68074b00e8a01d0c039e)) else (if k < 52 then 0x8078500efe01df403ba8077300ee201dbc03b58076900ece01d8c03b0 else (if k < 53 then 0x807a300f4201e7403cd8079900f2a01e4c03c88078f00f1601e2403c3 else 0x807c700f8601f0403df807b900f6e01ed403d8807af00f5a01eac03d2))) else (if k < 57 then (if k < 55 then 0x807e900fce01f9403f1807df00fba01f6c03ea807d300f9e01f3403e4 else (if k < 56 then 0xc00014000200003000040000601ffc03fc807f700fe601fc403f6 else 0x26800490008a0000f0001c0003400060000b0001400024000400007)) else (if k < 58 then 0x4240053c00a70014d002980052c00a500149002900051c00a300145 else (if k < 59 then 0x65800cac01940028b004f6009e00115802280044e0086c010c00217 else 0xab00155c02ab0053500a4a014540213004160082400ef001c60038b)))) else (if k < 66 then (if k < 63 then (if k < 61 then 0xcce018b803148062800c4e0189802af0055d00ab80156c02ad00559 else (if k < 62 then 0xf1a01df403968071d00d3c01a3803448067e00cf2019e0033480668 else 0x126c022f804470088b0107c020e004170082b010500208c03ef0079d)) else (if k < 64 then 0x153402a28053d00a6a01474028a8050d0099c012d8025a4049e00939 else (if k < 65 then 0x16dc02db005b580b3e0167802cec059b00aaf0155c02ab4055600aab else 0x18f2031b0063480c6701878030e4061b80c360179c02ef805de00b9e))) else (if k < 69 then (if k < 67 then 0x1cd8039ac071d80e3601b3c035f806bc80d6e01ad20359c064e00c7c else (if k < 68 then 0x1fbe03f3c07df80f9f01f1e03dfc07b780f3f01e5e03c7c075e00e9b else 0x24520486408c50115a022b004468088c011150217a04074080d80fef)) else (if k < 70 then 0x26b004a7c094f0129d0253804a6c094d01289024f2049a4092c81239 else (if k < 71 then 0x280c050100a00813bd0275a04eac09c68138b0271404d7409ad8135a else 0x2adc055a00aa70154802a8c054780a8c0151602a28051180a0b01414)))))
private def r72n97 (k : Nat) : Nat := (if k < 84 then (if k < 78 then (if k < 75 then (if k < 73 then 0x2e9805cf00b960171c02e1805a380b370166802c1c058200b030158e else (if k < 74 then 0x307c060ec0c1c018350306805f380be6817bc02f5805e300bbe0176c else 0x322e0641c0c5f0188e03116061780c2d818580309c0612c0c2401845)) else (if k < 76 then 0x3490069180cbf8197e032fa065ec0cbc01967032ae0651c0c9b81927 else (if k < 77 then 0x371e06dbc0daf81b4f0367e06cbc0d8f81b0f03516069ac0d3401a4b else 0x3856070a80e1401c260384a070900e1181c120380406fbc0def81bbf))) else (if k < 81 then (if k < 79 then 0x3c16078280f0301e0303adc075780eab01d0e03a0c074140e1701c2d else (if k < 80 then 0x3eba07d680f9f01f3d03e7407cd40f5581e6b03cd4078ec0f1d01e36 else 0x424c0845810668207d040f8080b410160202703fbc07eb80fd681f5e)) else (if k < 82 then 0x444e0889410b78216e042da085b010b58216a042d00859c10ab02136 else (if k < 83 then 0x451a08a28113e8227a044f008974112d02258044ae088b4111502228 else 0x47de08f7811e7023be0475c08e3811bf0235e0467c08cb8118f022ad)))) else (if k < 90 then (if k < 87 then (if k < 85 then 0x4a8e090fc121e8243b04874090e4121c02437048680908c120982403 else (if k < 86 then 0x4d7e09af413558269b04d16099ec13258262b04c360982c12bc02548 else 0x50180a024140402805050080a00813ef8279f04f1e09dfc13a78272f)) else (if k < 88 then 0x54900a8b0151482a28054480a67014ae02959052980a52414a28280d else (if k < 89 then 0x58300b05c160a82c14057380ad7015ac82a9c055180aa24152602a49 else 0x5eb40bd5c175602e9c05d340b5e416ac82d570583a0b070160d02c19))) else (if k < 93 then (if k < 91 then 0x606e0c0d418118301305f9a0beb417d602f7d05ef80bde817ae82f5c else (if k < 92 then 0x639e0c5fc18be0315f062b80c55c181f8303d060780c0ec181d03038 else 0x66b80cd6c19978332c066560cc94193d8325b064ae0c8ac191383225)) else (if k < 95 then (if k < 94 then 0x6c340d8281abf0356e06ace0d0981a03034020679e0cefc19de0335f else 0x6e1c0dc241b838370206d5e0dab81b4d0368a06cf40d9a81b250362a) else (if k < 96 then 0x70320e0601c0b03815070280e0481bcf0377e06ef20dcb81b9483727 else 0x74520e8981cce0396c072d20e5701cac839560703c0e0741c0e0381b)))))
private def r48n97 (k : Nat) : Nat := (if k < 72 then r48n72 k else r72n97 k)
private def r0n97 (k : Nat) : Nat := (if k < 48 then r0n48 k else r48n97 k)
private def r97n121 (k : Nat) : Nat := (if k < 109 then (if k < 103 then (if k < 100 then (if k < 98 then 0x76da0ed741da683b2d075780ea701d4d83a6c074d60e9a41d1603a2b else (if k < 99 then 0x78ae0f1581e0603c090780e0f0181e0283bde0779a0eef41dce83b8d else 0x7a8e0f5181ea283d04079380f1f01e3c83c6c078d20f19c1e2e03c59)) else (if k < 101 then 0x7d180fa2c1f4483e7807cd00f9601f0403d4e07a980f52c1ea483d48 else (if k < 102 then 0x820e10404202384017080280ff381fbf03f7c07ebc0fd701fab83e8e else 0x8478108b0210e0420c08314105e820bc0411a082301045c208504108))) else (if k < 106 then (if k < 104 then 0x871410d2821a4042cf0859c10b34215e042ac08518109f0212e0424c else (if k < 105 then 0x8c5a1187423068454808a3011450222f8444f0888a1107c220a84414 else 0x8e3211c60238a046df08dbc11a7423468467d08cda1197423268463d)) else (if k < 107 then 0x90d6121a8243484868090ce121582423048360904c11e2423a484748 else (if k < 108 then 0x947c128b8250f04a0e0925e124a8249484925092481240824378486e else 0x980e1301425cd04b5a096b212bbc255f04a9e0951c129f8252f04a4e)))) else (if k < 115 then (if k < 112 then (if k < 110 then 0x991e13228263f84c7a098f01317c262d04c58098ae1303c260504c08 else (if k < 111 then 0x9c1413804269f84d3a09a72134e0269b84d3509a461344c268184caf else 0x9f3613e2c27bd84f5b09e9613cac278d84f0b09d5e1387c270d04e0f)) else (if k < 113 then 0xa0bc14174282d8505a0a0b214160282b850560a08a14094280a84fab else (if k < 114 then 0xa43a1486c290d052180a42814628289d051380a2341446028898505f else 0xa65214c642984852bd0a55a14aac29468528b0a49a1492c292505248))) else (if k < 118 then (if k < 116 then 0xa836150582a0a0539f0a73a14e6c29cd053890a6f214da429a485339 else (if k < 117 then 0xaa0c154102a81855020aa02152fc2a378546b0a89e1512c2a230541f else 0xacd8159302b1e0562c0ac381543c2a870550c0aa16154282a8405507)) else (if k < 119 then 0xb06e1609c2bc58574b0ae9015c6c2b8c057140ad9e15b382b460567c else (if k < 120 then 0xb29a165282c9f8593d0b274164d02c3f8587d0b0f6161e82c3c05847 else 0xb67616ce82d6f85abf0b57a1693c2d2685a4b0b3be166bc2cd68594f)))))
private def r121n146 (k : Nat) : Nat := (if k < 133 then (if k < 127 then (if k < 124 then (if k < 122 then 0xba50174982e8f85d180ba2c174482e5785c8f0b8de171a82e3405bab else (if k < 123 then 0xbe3017c482f7785ede0bd5c179b82f2705e2e0bc3c175bc2eb405d2f else 0xc0d6181383025860460c03c1806c300b060140bf1417ca82f9405f1a)) else (if k < 125 then 0xc25e184b830968612b0c254184a03093861230c22418408305f0606e else (if k < 126 then 0xc67418cd0315f062ae0c5561893831258624a0c43c1886c310d06214 else 0xc8f6191e8323c864780c8ce1915c3223864170c75618d2c31a50633b))) else (if k < 130 then (if k < 128 then 0xca8c194f8329d865360ca6819478328d865160ca281944c323f8647e else (if k < 129 then 0xccbe19978332b0663f0cc7c198d8331a865be0cadc195ac32a70654b else 0xd07e1a0e8341a067be0ce9c19d2c338f0671b0ce2819bbc33378666e)) else (if k < 131 then 0xd2081a40c345f868af0d1561a17c342d8685a0d09e1a12c342506845 else (if k < 132 then 0xd6701ac60358406acf0d5781a93c352606a4b0d21e1a430348506905 else 0xd8d81b1a8362f86c5c0d8b41b15835c606b8b0d7141ae2435ac06b48)))) else (if k < 139 then (if k < 136 then (if k < 134 then 0xdc9a1b874370686d6f0dabe1b558368f86d160da2a1b33c365786cac else (if k < 135 then 0xdf341bda437ac86f490de321bc24376f86ecd0dd5a1ba74373686e5d else 0xe2061c378385f070bd0e0fc1c1f4383d8706e0e0da1c1ac383386f9c)) else (if k < 137 then 0xe47e1c87c39078718e0e2fc1c5e0389f071380e26e1c438388407107 else (if k < 138 then 0xe7161ccf4399d873380e5de1cb7c395f872af0e51e1c9fc39378724f else 0xea541d4a43a94075260ea481d48c3a890746b0e8b61d15839de8738d))) else (if k < 142 then (if k < 140 then 0xecd01d9783b2c876580ecac1d8f83b1c876380ec6c1d8d43a970752b else (if k < 141 then 0xef341de283bb50775a0ee941dce83b8d0769e0ed1c1da243b3707669 else 0xf22a1e4503c89879010f17a1e1743c2d8783d0f0761e0d43bd7077ab)) else (if k < 144 then (if k < 143 then 0xf6781ecec3d9c87b350f59a1ea743d4e07a9b0f23a1e4703c8d87919 else 0xf8981f1203e2387c460f88a1f0103dde07b9c0f7361ed703dad87b59) else (if k < 145 then 0xfcd81f8303f0307d780fad01f59c3eac07d570fa101f41c3e8307d05 else 0x10112201e040340804810050200603fc607f7c0fef01fd703fac07f57)))))
private def r97n146 (k : Nat) : Nat := (if k < 121 then r97n121 k else r121n146 k)
private def r146n170 (k : Nat) : Nat := (if k < 158 then (if k < 152 then (if k < 149 then (if k < 147 then 0x10648208904102082021039e2043040478808e1011a2023040458808a else (if k < 148 then 0x10892210a4420c88409106de20db041a78834c1068c20cbc419608326 else 0x10a78214e8429b885341093e21278424e8849c1093621268423488459)) else (if k < 150 then 0x10c022173442d6885ac10afa215f042bd0854d10a982152842a38853d else (if k < 151 then 0x10e8a21cd443928870510c3e21878430b8861610c2a21850430988612 else 0x111be222bc44568882f1105a220a843af8875e10eba21d6c43ab88756))) else (if k < 155 then (if k < 153 then 0x1144e2289844f7889de1139c226f844d70896e1129c224f844970890e else (if k < 154 then 0x116d422d9c456f88acd114fe229f4453e08a6d114ce228bc451688a2c else 0x1197e232f4465e08cab118f6231ac461d88c0b1175822df045bd08b6c)) else (if k < 156 then 0x11c9e23928471f88e3a11c682383c470508e0411c06235fc468788d07 else (if k < 157 then 0x1203c24070480d890191202823de847a508f4711e7423cdc479a08eaf else 0x1223a244344867090be1217824278484e0909b1209c24130482589049)))) else (if k < 164 then (if k < 161 then (if k < 159 then 0x1240a248104900891df123bc2473448de891ad1233a245f448ae8913d else (if k < 160 then 0x1257c24978492d8924e1249624914490f0921b1242a2485049070920b else 0x128502502049e7893bf1277824d7c49ae0935b1269e24d3049a589345)) else (if k < 162 then 0x12a9c255304aa58954a12a8e2523c4a470948c12916252284a3409448 else (if k < 163 then 0x12cfc258384b03895ce12b7c256f04ad7095ac12b56255f04abd8957a else 0x130b6261684bdf0977e12ef625d384ba58974712e1c25c2c4b8389704))) else (if k < 167 then (if k < 165 then 0x134262680c4ce7899af133582657c4cae0995a1317e262bc4c558985f else (if k < 166 then 0x1363426c5c4d8a89a3f13478268ec4d1c89a371346c268d44d1a09a23 else 0x138122701c4e0289bbc1375626df04dbd89b7a136b826d5c4d8e09b1b)) else (if k < 168 then 0x13a0e274144e8089c9f13934271fc4e3d09c79138b4271644e2b89c0a else (if k < 169 then 0x13abe275784eac89d5713a3e274784e8c89d1713a2a2743c4e8709d09 else 0x13c4e278984f1289e2413c24278084ef789d9f13b3c275fc4ebf09d79)))))
private def r170n195 (k : Nat) : Nat := (if k < 182 then (if k < 176 then (if k < 173 then (if k < 171 then 0x13edc27db04fb509f6713eac27d184f8b09f0613c5e278b04f1509e29 else (if k < 172 then 0x142322845450578a0ae14158282ac504d0a07a140d42812850150a01a else 0x1443c2886c510a8a2121439c2867850ce0a15e142b828564508f0a11c)) else (if k < 174 then 0x146b628d5851960a32b1464c28c94515f0a25e144b6288b851158a225 else (if k < 175 then 0x14b7e295fc52b78a54f14a7e292f052160a42b1477828db051b58a35c else 0x14e5c29cac53938a67e14c7c298dc53170a62714c46297bc52ef8a5cf))) else (if k < 179 then (if k < 177 then 0x152d82a57054ab0a88b150b62a16054158a8281504a29ef853bf0a77b else (if k < 178 then 0x156282a83455060aa0b154122a82055038aa061540a2a81055010aa01 else 0x158ae2b0e4561c0ac371586a2ad3055a58ab491568e2ad1855a28ab24)) else (if k < 180 then 0x15bbc2b73456ce8ad8d15afa2b574568e8ac89158f22b1e0562c8ac58 else (if k < 181 then 0x15e7c2bce0579b8af3515e3c2bc60578b8af1515e262b8e4570c8ae13 else 0x160562c090580f0b01b160282c04857c70af7e15ef02bd7857ac0af57)))) else (if k < 188 then (if k < 185 then (if k < 183 then 0x164262c80c58f78b15f162bc2c47c588f0b1151617c2c13858258b02e else (if k < 184 then 0x166ae2cd1c59938b3171660e2c8f8591d8b2371646c2c8d4591a0b223 else 0x168942d0ac5a150b424168162d0285a020b402166fe2cdf059bd8b367)) else (if k < 186 then 0x16bbc2d6f85ade8b5ae16b5a2d6ac5aa70b54d16a962d5285a558b44b else (if k < 187 then 0x171122e1645c148b76e16eda2ddac5ba30b72616e0c2d8b85b070b602 else 0x174242e77c5cd78b9ad172be2e5745cad0b89f1713a2e2705c4d8b89a))) else (if k < 191 then (if k < 189 then 0x1757a2ea3c5d468ba8b1745e2e8b45d158ba281743e2e8745d0d8ba18 else (if k < 190 then 0x1781e2f0285e040bc05177562ed6c5dad0bb1b176342ec545d6f8babf else 0x17b9c2f6b05ec60bd5c17a382f4305e578bc8f179142f17c5e2d0bc58)) else (if k < 193 then (if k < 192 then 0x17e2a2fc505f578be4f17c942f87c5f0a0be0f17c142f8105f008bdcf else 0x17f1c2fe285faf0bf5a17eb02fd385fa50bf4817e8a2fc785f8d0bf18) else (if k < 194 then 0x182b83056860ac0c13e18278304e8609c0c1351819c3013860260bfae else 0x184b03093861250c2481848a3073860d70c1ac1831c3063060c50c15e)))))
private def r146n195 (k : Nat) : Nat := (if k < 170 then r146n170 k else r170n195 k)
private def r97n195 (k : Nat) : Nat := (if k < 146 then r97n146 k else r146n195 k)
private def r0n195 (k : Nat) : Nat := (if k < 97 then r0n97 k else r97n195 k)
private def r195n219 (k : Nat) : Nat := (if k < 207 then (if k < 201 then (if k < 198 then (if k < 196 then 0x1861030c1861828c3041860630c0861808c2ae1851c30a28612f0c25a else (if k < 197 then 0x1897a312b462368c45d1889a310b4620e8c30f1861a30c3061858c30a else 0x18b383166c62cd0c58918af2315a462a48c53918a323137c626f0c4cd)) else (if k < 199 then 0x19094320f863c58c71b18e3031a3c63378c66818cbe31960632b0c59e else (if k < 200 then 0x192d43253c64a50c9461927e324e8649b0c8ef1915e322b864278c84e else 0x1964c32c9465918cb12194de3293c65230ca1f1942c3285064d78c96f))) else (if k < 204 then (if k < 202 then 0x198de331b066340cc3f19878330e0661b0cb2e1965832cac65950cb27 else (if k < 203 then 0x19c2e336fc66c78cd8b19ade335ac66b40cd1f19a363345866678cc8f else 0x19e6833c70678a0cf1319cfe339f0673d8ce7a19cce3395c67238ce37)) else (if k < 205 then 0x1a138341f4683e0d0791a05a340b068148d02719f1833d30679e0cf38 else (if k < 206 then 0x1a312345f068bc8d1781a2b23456068ab8d1391a270344dc689a8d09d else 0x1a62434a34693e8d2781a4ba34960692b8d22d1a4503489c69128d19c)))) else (if k < 213 then (if k < 210 then (if k < 208 then 0x1a80a35008698f8d31d1a63834c6c698d0d3181a62c34c54698a0d313 else (if k < 209 then 0x1a8de351b06a2f8d45c1a8ac350bc6a160d4261a84a3503c6a060d406 else 0x1ac8c359146b1a0d6241ac08356306abe0d5781aad8355a06ab38d4cf)) else (if k < 211 then 0x1b07e360f46bbc0d7281ae4e35c206b838d7021ac9e359386b240d647 else (if k < 212 then 0x1b4ce366fc6cde8d9bc1b3563666c6cc58d96b1b2b6364ec6c858d8df else 0x1b60e36c186d818dadf1b53e36a746d3f8da7d1b4f2369bc6d368da69))) else (if k < 216 then (if k < 214 then 0x1b95c372786e470dc6e1b8bc370f86e070db691b6ce36cdc6d9b0db09 else (if k < 215 then 0x1bc72378d86ed78dd9a1bb14375a86ead0dd2a1ba14373bc6e6f0dcce else 0x1bf1837ce06f960df281be4637b3c6f4f8de9c1bcde379b06f348de3f)) else (if k < 217 then 0x1c13a381f8703e8e0791c09c3813470248e0471c05c380b470148e027 else (if k < 218 then 0x1c4ce3895871230e2261c35c3867870cd0e17e1c2f4385e4706f0e09e else 0x1c8043900471d68e34d1c65a38ca871920e26e1c4da389ac71350e268)))))
private def r219n244 (k : Nat) : Nat := (if k < 231 then (if k < 225 then (if k < 222 then (if k < 220 then 0x1c95e392ac72178e42b1c8543907c720d8e41a1c8243903c72058e40a else (if k < 221 then 0x1ccfe398bc73138e60f1cc0e3980872d58e57b1caf43946c728d0e4bf else 0x1d1583a230742e0e84c1ce7e39cf8739d8e7381ce6e39c8c73898e703)) else (if k < 223 then 0x1d42e3a85074c78e98d1d3143a62474ac0e9481d2103a33c74670e8cd else (if k < 224 then 0x1d6023ab7c754f8ea7f1d4fa3a9e475278ea491d48e3a87c750e8ea19 else 0x1d93a3aeb875cf0eb9a1d6fc3ade8758f0eb1a1d61c3ac2875848eb07))) else (if k < 228 then (if k < 226 then 0x1dc0a3b6fc76cf8ed9b1da5e3b4ac76948ed1b1da323b448766f8ec9f else (if k < 227 then 0x1e13e3c1fc78278f02f1de483bc5077890ee5f1dcb63b96477228ee15 else 0x1e37c3c6f078d58f19b1e3163c5ec78ad8f13b1e1de3c37c78678f0bf)) else (if k < 229 then 0x1e51a3c9f4793d0f2781e49a3c92879240f2471e45a3c8a879138f224 else (if k < 230 then 0x1e67a3ccf0799d0f3381e6683ccb479960f32a1e6503cc9079918f2ad else 0x1e8bc3d0b87a0f0f40e1e79a3ceb079c68f38c1e7143cd3479a60f348)))) else (if k < 237 then (if k < 234 then (if k < 232 then 0x1eaf43d5b07ab50f5681ea383d4687a8c0f5171ea2c3d3387a570f46e else (if k < 233 then 0x1ee2e3dc487b3c0f6681ecce3d8a07b138f6261eb583d6307ac50f57c else 0x1f2743e4e47c9a0f8ad1f09a3e1287c1d0f8341eef03dca07b938f718)) else (if k < 235 then 0x1f4ac3e9147d0a8f9ad1f33a3e6687cb68f9691f29a3e5287ca48f93d else (if k < 236 then 0x1f6ce3ece47d9b8fb361f6343ec647d8b8fb161f6263e9747d2c8fa57 else 0x1f9183f1b47e360fc3d1f8783f0e47e1c0fc361f6f43ede47db50fb69))) else (if k < 240 then (if k < 238 then 0x1fad03f4a47e940fd261fa323f4607e8b0fd121f99a3f2747e4e0fc8d else (if k < 239 then 0x1fc8c3f8f07f1c8fe361fc683f8707f0c8fe161fc283f84c7ec48fd69 else 0x1fe1a3fc307f840ff041fe063fc087f808fe9c1fcd83f9a47f260fe49)) else (if k < 242 then (if k < 241 then 0x2001a40030800590009200104001c80031000520008c000d800130001 else 0x204d0409218901102382046c408d0811410226204484049080079000e) else (if k < 243 then 0x2082c41054820a3041360824ccc0881de1039e20738c8c4c81c632301 else 0x62a02414d482929041f2083c41074820e1041b2083441064820c10417)))))
private def r195n244 (k : Nat) : Nat := (if k < 219 then r195n219 k else r219n244 k)
private def r244n268 (k : Nat) : Nat := (if k < 256 then (if k < 250 then (if k < 247 then (if k < 245 then 0x20c96419258b011055f20abc4157482ae1055b20ab44156482ac31512 else (if k < 246 then 0x20d7a41af0834f1069d20d38419b883369066c20cd64193883269064c else 0x21050420998411b370120eda41db083969072c20e4ccd8499b00906be)) else (if k < 248 then 0x672024267884ce9099c212dc425b484b61096b212d2421a0841c10836 else (if k < 249 then 0x2155e42ab8855690aac65446ca849950110a6a21494428e8851533912 else 0x2187c430f0861d90c396762442ef885c710b3e2167642cb8859590b28))) else (if k < 253 then (if k < 251 then 0x21d1acb80c873590d7c21a6e4349d9e0110cbe2197843278864e32c13 else (if k < 252 then 0x6208ccfc8d9f89b3f0321f7e43e7c87c790f6f21e9e43cfc879790ebd else 0x22418c4514888a911142220a4441180a2b3056220dc441b488271104d)) else (if k < 254 then 0x2271e44e399923b32466648a44ab089461126c224b844930891e1121c else (if k < 255 then 0x22a704547c8a8e9151860aaec91188a2d1145822894451218a22b3367 else 0x22cba459698b2b1164e22c9a459298b233164522b1e456348a9f9153d)))) else (if k < 262 then (if k < 259 then (if k < 257 then 0x22eb245d248b9c9171922e12cd9588b57116ad22cdc459b48b351165e else (if k < 258 then 0x23030460588c0ab085722f3e45e788bce9179c64eaec9d5993a291769 else 0x6128cca1188c3511868230b4461618c2b1183a23070460d88c1a9181a)) else (if k < 260 then 0x2325a464b08c959192a23252464a08c93919262324a4649184b3b0956 else (if k < 261 then 0x2361a46c288d8430b47674ce468fc8d1f11a1f2343cc295c8c979192e else 0x2380eced588dd711bad2371c46e3595a311b3e2367a46ce88d9c11b0e))) else (if k < 265 then (if k < 263 then 0x238fc471f48e3e11c7b238f4471e48e3c31c67638aec711c8e1b91c17 else (if k < 264 then 0x23d1a479bc8f3691e6823cbe479748f2c31e5623a7e4743d86a391c7f else 0x240f04816197b3b2f4723ed647d6c8fa591f3b23e3647c2d9f2b91e8f)) else (if k < 266 then 0x24338485f090ae1212c242184823c90471208d24118c822d904532089 else (if k < 267 then 0x62714c4e24919212304244544882981453318b66314cc62490de121ac else 0x24a52c9268922d124592469e48d3891a69234c2469648d2891a492348)))))
private def r268n293 (k : Nat) : Nat := (if k < 280 then (if k < 274 then (if k < 271 then (if k < 269 then 0x24c28c1a698344b359b24b7e496f492cf9259d64b36494bc92969252b else (if k < 270 then 0x60f144987c930f1261d24c384986c930d1261924c304985c930b12615 else 0x250b44a0a89412b379b24ebe49d7493979272d24e4a49c3c938692705)) else (if k < 272 then 0x2545e4a8b99ccd129be2537a4a6b894d6b29ab2533c4a67594cdb299a else (if k < 273 then 0x256de4adb895b692b6b256d44ada495b431bab637344ac98958333aab else 0x2597c4b2b9965592c9f2593ccb26d964d12c0f2581c4b02c960512c09))) else (if k < 277 then (if k < 275 then 0x25c744b8e4971c12e3725c6c4b8d4971a30eab61d164b4bc968792cbf else (if k < 276 then 0x262904c4e0989413118260f84c131886792e3f25c7c4b8f4971e12e3b else 0x6259e4c8e8991b93234264544c89c9912321cf6439cc873498bc13158)) else (if k < 278 then 0x2661c4cc3499861330b266144cc249984303cf6079cc0f34993d1324a else (if k < 279 then 0x26a32c177d82ef334df669bccd3349a569349d268fa4d1749a269330f else 0x66b9e4d67c9ace1353f26a784d4e49a979352c26a52c17bc9a8f9351c)))) else (if k < 286 then (if k < 283 then (if k < 281 then 0x26e2ac1f789b561369c64dbc4d9709b2d1365926c984d9289b24b16cd else (if k < 282 then 0x26efe4ddf09baf9375c62fbe4dcbc9b961372726e4a4dc7c9b8e13717 else 0x272f44e5e59c77b38ce2715c4e2789c3f1385e2709c4e0f89c171381e)) else (if k < 284 then 0x274da4e9b18d77b1ade6359c4e8d89d1313a16273584e67194ef1397c else (if k < 285 then 0x278784f0e89e1c93c1f278384f0689e0c93b3a27654c2fbc9d3793a6e else 0x27ab64f52c9e9d93d2b27a36cf33c9e5793cac2793e4f271966f13c3f))) else (if k < 289 then (if k < 287 then 0x28038c3f7c9f3f93e5f63dbe4f6fc9edf13dbd27b78cb7bd96ef93d7b else (if k < 288 then 0x6a20250478a08b941152822850438a0839410528208d0405b8011401e else 0x6e60250ef4a1ce9437d286ba50cf4a18e9417e282bcd444ca0a735103)) else (if k < 291 then (if k < 290 then 0x6a826d500daa00944372886a510d0a2039440528808d100db989b7312 else 0x28d18d980db3013660128cf051960a3241463828c10516f0a2a61454b) else (if k < 292 then 0x2906e520d4a40e148172902ad204ca38e1470c68e0251a3ca3471468d else 0x29578528f8a51e14a3b2943c52870a50db4a13292f652171ac099483c)))))
private def r244n293 (k : Nat) : Nat := (if k < 268 then r244n268 k else r268n293 k)
private def r195n293 (k : Nat) : Nat := (if k < 244 then r195n244 k else r244n293 k)
private def r293n317 (k : Nat) : Nat := (if k < 305 then (if k < 299 then (if k < 296 then (if k < 294 then 0x6f646dec0ca5df94b9f296fe52d7ca5a794b3f2963e52c3dbd0114abe else (if k < 295 then 0x2985c530b4a61614c2b29854530a4a61414c2529848d308da60934c02 else 0x29adc535b0a6b514d6929ad0d748dae8935d0229a6c53458a68314c2f)) else (if k < 297 then 0x29e9c53d30a75794eae29d5a53ab1b71194e7a29cb453928a70d14e0a else (if k < 298 then 0x2a0bc54174a82e1505b2a0b454165a82bb50566a08a54094a80ab7f02 else 0x2a29e54535a8a39512f2a25a5449ca8921511f2a23a5445ca88a1505f))) else (if k < 302 then (if k < 300 then 0x2a89455125aa239542a2a8525509db1ab9531b2a632dc95ca8bf9517d else (if k < 301 then 0x2aa1455424aa84155072aa0c55411a2a3b454668a8ad9158aa3d15479 else 0x2aef055d20ab94157186ec8a55934ab261550f2aa1c55434aa861550b)) else (if k < 303 then 0x2b04e5607cac0e9581c2b02ed2158abc79578e2af1a55e31b3a3b6746 else (if k < 304 then 0x2b26c564d4ac9a349576f08ede114ac3f9587d2b0f8560bcac169582c else 0x2b43656865a52b1593f2b27c564f4ac9e1593b2b274564e4ac9c15937)))) else (if k < 311 then (if k < 308 then (if k < 306 then 0x2b648de91cad5f95abc2b53e56a71b52b95a2f2b458568acad0f95a1c else (if k < 307 then 0x2b8d4571a4ae3435c466d6ce56decadbd15b4b2b694d6d1cad9595b27 else 0x2bcfc57938af1715e1e6daac574a8ae9495c6f2b8dc571b4ae3615c6b)) else (if k < 309 then 0x2bf5a57eb0afce95f9c6deac57d34afa615f4a2be92df99dbf2b37e46 else (if k < 310 then 0x2c2bad466cb096961272c24a58434b083961056831458274b04e16029 else 0x2c43c58874b10d162182c42e58858b10a9621468536d0a69a1449617d))) else (if k < 314 then (if k < 312 then 0x2c8105901cb202b448b6891458da0b1ac3539a2c67058cd8b19a9621f else (if k < 313 then 0x2c8b459160b21d164382c86e590d4b215164282c84e59095a2559640a else 0x2cc1859818b302b468b6eb1259634b2c61656d2cad8595a0b23d16478)) else (if k < 315 then 0x6af14d5e24b39a167242ce08599b4b3361665d2ccb8598d8b31a9660d else (if k < 316 then 0x6d1165a1ecb4359685b2d0765a0acb4059674f2ce9c59d34b3a63578b else 0x6f336de62cb4d79699f2d31e5a5fcb4b79695f2d17e5a2f4b45e368ab)))))
private def r317n342 (k : Nat) : Nat := (if k < 329 then (if k < 323 then (if k < 320 then (if k < 318 then 0x2d6145ac20b58396b0569716d2e28b54616a3c2d4705a8b0b51434aab else (if k < 319 then 0x2d6b45ad61adcd96b3a2d6705acdcb59a96b2a2d6505ac9cb592b4bab else 0x69d14df669bec516dae2db3c5b638b69f16d2e2da1c5b2b0b5bd16b78)) else (if k < 321 then 0x2deda5bdb0b7b516f686bd56d7a6cb71396e262dc4a5b81cb70316e05 else (if k < 322 then 0x2e2725c464b884b70de2e03c5c075bfc496fad2df585be34b7c636f8a else 0x2e4b45c961a96fb52de6a59a5c67cb8cf1719d6c3bed8778b8b497149))) else (if k < 326 then (if k < 324 then 0x2e6d05ccecb99c173362e6365cc60b98b343df2e4be5c978b92e9725b else (if k < 325 then 0x6ab9cdd33dba67174bc2e9585d230ba361744c2e8785d031b1e79736b else 0x2eb7a5d63cbac6b65cf2eade5d5b4bab5975682ea9e5d534baa597548)) else (if k < 327 then 0x2ecda5d938bb26b56ce2ec685d838bb06976062ec08d1b3dbaef975bf else (if k < 328 then 0x2f07e5e0f4bc1b1781f2f03a5e059bbef9771f2ee3a5dc3cbb869766e else 0x2f4f25e9e1ad6797a372f42e5e81db4f79796b2f2d4de37cbc379786d)))) else (if k < 335 then (if k < 332 then (if k < 330 then 0x2f6745ece0bd9a17b0b2f6145ec20bd8217a7f2f4fc5e9f4bd3e17a7b else (if k < 331 then 0x2f97e5f2f8be5797cae6d9dedafbdb5e7b6bce2f6965ed28bda417b3b else 0x69fded3f79a7e717e162fc0cd3b35b6e717d3a2fa705f428be8437cef)) else (if k < 333 then 0x3005ae0048bf9717f2d2fe585fca8bf9497f282fe4e5fc98bf9297f24 else (if k < 334 then 0x302de605b8c0b69816b302d4e448dc889181363024c60459d8091802e else 0x3085c61095c211bb323306be60d79d1011823a30470608a8c11438223))) else (if k < 338 then (if k < 336 then 0x30af2615e0c29b9852730a2eed08cc22f9845e3087e610f8c21a9842f else (if k < 337 then 0x30eba61d6cc3ad3a62330c76618e8c2bf9857e30afa615f0c2bd9857a else 0x3100e62018c402b880371004e2005db89987bf30f7a61ebcc3d6ba723)) else (if k < 340 then (if k < 339 then 0x3129262521cc81b99027320262450c4079880d3101862028c40498808 else 0x3157c62a3cc54718a5f314bc6296cc52c1894e3129a62530c4a59894a) else (if k < 341 then 0x71826eec09dd8098bbc3175862e30c5ae18b3c3165862c71dd1198abf else 0x31c5263865d68118d5a31ab06316cc61d98c3a3186a6306cc60d18c15)))))
private def r293n342 (k : Nat) : Nat := (if k < 317 then r293n317 k else r317n342 k)
private def r342n366 (k : Nat) : Nat := (if k < 354 then (if k < 348 then (if k < 345 then (if k < 343 then 0x31e7063c78c78e98f1a31e30e3c4cc74f98e9d31d38eb84dd70098e59 else (if k < 344 then 0x3205a640b0c8139902677e2463eb8c7d698f8e31f1aebc08c79f18f3d else 0x3237a644b4c8959910d32216e0519d8229907d320f8641b4c83639067)) else (if k < 346 then 0x3267464ca9d933bb2563257c64a78c9471927e324dc648f8c9171920e else (if k < 347 then 0x3280e65015c223193af3275c64eb1d1b3ba3567468c64de8c9b51935a else 0x32a5a654b0ca959952932a50e159dca2b994373286a6509cca12b8467))) else (if k < 351 then (if k < 349 then 0x32c1e656f4cace9959c32b1a65631d2a29953d32a78654ecca9c99538 else (if k < 350 then 0x32eb865d6dcbab3b65776c8e65afccb4f9967f32cde6597ccb1f9962f else 0x7308aedd14cbde997bc32efa65df0cbbd9976d32ed865dadcbb39975d)) else (if k < 352 then 0x334b0ee514cc869990c3309e66134cc261984a3309266121cc23b9846 else (if k < 353 then 0x3360e66c15c5a3b8b463357866a71d52b99a8c7548a66970cd2d99a59 else 0x336b666d61cdab99b383366e66cd4cd9599b283364e66c94cd8599b08)))) else (if k < 360 then (if k < 357 then (if k < 355 then 0x758ae6716cce2c99c3b33872670d4ce0599c093380aead1ccdbd99b78 else (if k < 356 then 0x33c0c67474ce8e19d1a33a3267460ce8b99d1533a28e355dc6ab38d45 else 0x33e70679f4cf36b9e6733cbae7958cf1699e2733c4c67894cf0699e07)) else (if k < 358 then 0x34074680a8d00d3bf4533f3a67e70cfc699f8c75e8a67cf4cf9e19f39 else (if k < 359 then 0x3423e68479c0cd1a0af3415c682b4d0563a0ab74134681e8d0351a04a else 0x34470688dcd11b1a234344506889cd1131a22470556ec6acd0979a12e))) else (if k < 363 then (if k < 361 then 0x34856ece2dd9c51a36f346dc68db0d13c1a2687255668921c945b928a else (if k < 362 then 0x34a3269461c2cdb859a3497e692f9d24dba48b348f6691acd2259a43b else 0x74b12694fcd29e1a53934a70694bcd2961a52934a50e16acd28f9a51c)) else (if k < 364 then 0x76f1669dfcd3be1a76f34ed8e5eacd31cbb58b34b3e69670d2c79a58c else (if k < 365 then 0x354106a814d50238a8b71514e2a25dcc51a91e35238ee22cd4479a88c else 0x3566e6acd0d5941ab2735648e2eacd5079aa0e3541a6a830d5059aa09)))))
private def r366n391 (k : Nat) : Nat := (if k < 378 then (if k < 372 then (if k < 369 then (if k < 367 then 0x35b1a6b5f4d6a69ac49358726b0d0d60c9ac14356f06ad21cdc59ab38 else (if k < 368 then 0x35cdee7aacd7179ae2735c4c6b87cd70b9ae1671d34ef66ddec49ad9d else 0x35ebc6bd74d7ae1af5a35eb26bd61cfcdb9f9a73f126bcd4d78a9ae7f)) else (if k < 370 then 0x362346c43cd8871b10b36214e0735d8671b06e360d86c138d826390ce else (if k < 371 then 0x364146c818d9023b1ef3637e6c6f8d8d79b1ae743de6c47cd88f1b11b else 0x368086ccbcd9971b32c3664e6cc98d992b83ef707bc6c9a8d925392ce))) else (if k < 375 then (if k < 373 then 0x36a386d46cda8cbb4ef368be6d178da279b44e7299a6d03cda071b405 else (if k < 374 then 0x36cf2e5bbdcb6fb96cf36c0eed73cdadf9b5bc36b3e6d671d2ef9b51f else 0x36e7c6dcf4db9e1b73b36e746dcdcdb9b1b73570fbee1f3cdb3d9b67a)) else (if k < 376 then 0x3731c6e634dcc63a9cf7539cea734dc8c1b9087719e6e2bcdc561b73f else (if k < 377 then 0x755be6e97cdd2f1ba5c374b66e964dd279ba4e374986e92cdd24b9acd else 0x376146ec14dd823baef7759eeeb38dd5f9babe375786ea7cdd4f1ba9c)))) else (if k < 384 then (if k < 381 then (if k < 379 then 0x3793a6f174de269bc1d3781aeafbcddad9bb5a376966ed29cde69bb0b else (if k < 380 then 0x37c2a6f83cdf031be0571d9a6f568deacbbcdf779bcef334de5e9bcad else 0x37f3c6fe71d7ef1bf1e37e386fc68df8c9be6f37cbee7b78df0f9be16)) else (if k < 382 then 0x3807a700f0e01d9c0393806e700d8e01a3c02378026eff38dfd71bfac else (if k < 383 then 0x7c406709ece1359c22b38416706bce0d69c17f382fa705e8e01f9c03e else 0x3881271021e2011c39f3873870e30e18f9c31c3857e70af5f111be213))) else (if k < 387 then (if k < 385 then 0x38a2cf1448e2579c49f3891ef9009f2009c42f38854710a0e2079c40a else (if k < 386 then 0x38efc71db8e3971c71e38e1c71ab0e34e1c66d38cd8719a8e3349c526 else 0x3905a720b0e4139c8263903e72074e40e1c8177ee46fdc49fb811c7ae)) else (if k < 389 then (if k < 388 then 0x7b226f6448e48a9c905390fe721f4e43e1c86f390da721b1ec119c82f else 0x7980272df4e5149ca283943272860e4af1c95d392b87256ce4ad1c959) else (if k < 390 then 0x39a9e73530e6a51cd4939a90f740dee809cd2439a087307ce6079cc0c else 0x7de0273db4e7b61cf6a39ed273da0e7141ce1879c2473821e7013ce01)))))
private def r342n391 (k : Nat) : Nat := (if k < 366 then r342n366 k else r366n391 k)
private def r293n391 (k : Nat) : Nat := (if k < 342 then r293n342 k else r342n391 k)
private def r195n391 (k : Nat) : Nat := (if k < 293 then r195n293 k else r293n391 k)
private def r0n391 (k : Nat) : Nat := (if k < 195 then r0n195 k else r195n391 k)
private def r391n415 (k : Nat) : Nat := (if k < 403 then (if k < 397 then (if k < 394 then (if k < 392 then 0x782aef051ce83d9d04b7a08e73eb4e7d61cf9d39f38fbc48e7c63ef02 else (if k < 393 then 0x3a41e7481ce9021d13f3a27c744f4e89d9d13a3a26e744d4e89a3c167 else 0x3a71e74e39f1a39d31f3a63674c60e93f9d24f7a48e748bce9139d224)) else (if k < 395 then 0x3a8de751b8ea351d4693a8d0f519dea2b3d4463a84c75018e9df9d3be else (if k < 396 then 0x3ad7c75ab9f3339d65e3acb675968eb271d64b3ac9475490ea8a3c556 else 0x3ae5475c9ceb929d71b3ae3475c5ceb8a9d70b3ae1475c1ceb82bc746))) else (if k < 400 then (if k < 398 then 0x3b21c7642cec851d87f3b0be7607cec0b9d8153aef475d6cebad1d72b else (if k < 399 then 0x7f4aefe958ed5e9da8d3b4ba76934ed169da1d3b35c76478ec8d9d91a else 0x3b80876e78edcebeb577d6acfad14edbc9db593b69276ca4ed8c9db09)) else (if k < 401 then 0x3ba10f3518ee2f9dc5e3b89e77139ee229dc153b8287703cee071dc05 else (if k < 402 then 0x7fc8a77af0ef461de7c3bcb877930ef161de1c3bc18fb518ee951dd28 else 0x3c29678528f0359e04b7a11477eb8efc73ef463be9c77d28efa43fe47)))) else (if k < 409 then (if k < 406 then (if k < 404 then 0x78516fc66cf0de9e1af3c35af86acf0af9e15d3c2b678568f0a79e14d else (if k < 405 then 0x3c4de789b4f1279e24d3c47e788f4f11b1e2343c41e78834f1031e204 else 0x7891678dfcf1bf1e37c3c6f678de4f1bc3d3ab7a73678cdcf18bbf29b)) else (if k < 407 then 0x7eb14796f8f2d71e56e3ca9c794f8f28f1e4af3c87e790e8f2079e40a else (if k < 408 then 0x3cc5a798b0f3159e62a3cc5279898f3129e62478d56f1a29fad5bf59a else 0x7cf5679dacf3b51e75b3ceb4f5e68f38d9e71a3ce2c79c54f3831e62e))) else (if k < 412 then (if k < 410 then 0x3d21a7a430f4853c9893d13e7a274f44e3e89a3d0d27a164f41c9e819 else (if k < 411 then 0x3d4687a854f50a3ca9b7f3127a6f4f4d69e9ac3d23a7a470f48d9e91a else 0x3d8907b0e0f60c1ec083d6ba7ad35edc49ea5b3d496f6a24f51d9ea35)) else (if k < 413 then 0x3db587b4f0f69d1ed0c79b167b23cf6471ec8c7d916fb229f6449ec58 else (if k < 414 then 0x3df587bdb4f7b61ef6a3de9a7bd30f7a53df8a3dc367b82de744bfd8b else 0x3e2f67c578f8ae9f15b7a3befc3bdf86fbf0cf3e17e7c27cf83f9f06f)))))
private def r415n439 (k : Nat) : Nat := (if k < 427 then (if k < 421 then (if k < 418 then (if k < 416 then 0x7a5de7c8f4f91b9f2363e45a7c89cf9133f1de3e37c7c6f4f8bf1f17d else (if k < 417 then 0x3e85c7d0a1f9e71f3bc3e7187ccf8f99e1f33b3e6727cce0f93e9f26d else 0x7adbcf97bdf2ef3e5ce3ead47d4e8fa951f49e3e91cf9334fa1c9f438)) else (if k < 419 then 0x3ed7a7daf0fb4f1f66e3ecda7d9b0fb359f6693ecbc7d974fb2e1f65b else (if k < 420 then 0x3f0587e098fbbd9f76b7afde7dd6cfb959f7273ee4c7dc95fb671f6be else 0x3f0fa7e1b4fc363d8ef3f0baf6378fc1e9f83c3f06e7e0d8fc1a9f82d))) else (if k < 424 then (if k < 422 then 0x3f4567e8a4fd141fa257f3bc7e6f8fcde9f9bc3f33c7e674fcce3e9df else (if k < 423 then 0x3f62a7ec51e5efbcbde7d5befab3df5669fa5b3f4b27e960fd1c1fa35 else 0x3fa707f4b0fe949fd283f8bc7f170fe1f1fc3c3f86a7ec78fd8e9fb17)) else (if k < 425 then 0x79f9a7f92cff243decf7bd9cf7b34ff121fd9c3fb18fb734fe9e1fd39 else (if k < 426 then 0x60010c0010ff871ff0d3fe187fc28ff849ff083fe0e7fc18ff823cfcf else 0x4001c8003500062000b40014800250004200074000c8001500023000c)))) else (if k < 433 then (if k < 430 then (if k < 428 then 0x4045a808adc0a62016b402d28052d00a4b41084023680465008b20114 else (if k < 429 then 0x4067480ce5019c203374066c80cd5019a3034c7849080af9015ea022e else 0x408d6811a502272044c4089681125a2042033f4067c80cf5019e2033b)) else (if k < 431 then 0x68a90d14110292a051578810812f9025e2049e40938e113102372046c else (if k < 432 then 0x40e4e81c91a3462055f40abc8157502ae2055b40ab48156502ac3454c else 0x410f08212104142081878e9081df903bea074e40e9ad1c3103972072d))) else (if k < 436 then (if k < 434 then 0x4145482869e4a42099e4133a8223d04472088d41118e2031c40438804 else (if k < 435 then 0x4163682c65058ba0b164155e82ab90556a0aac71518e2921053520a4a else 0x61a90f3011064ea0c9c4185a830b10614b8b4c416f682de505b5a0b69)) else (if k < 437 then 0x41cdc839b10735a0e6969d18835f5069720d2d41a4e83479068ea0d17 else (if k < 438 then 0x41f3e83cbde70420ebe41d7883a79074e38e4c41cfc839f1073da0e79 else 0x4223684469088aa1114420f68412d08243401d79f18f3d31e78620fbf)))))
private def r391n439 (k : Nat) : Nat := (if k < 415 then r391n415 k else r415n439 k)
private def r439n463 (k : Nat) : Nat := (if k < 451 then (if k < 445 then (if k < 442 then (if k < 440 then 0x424d4849a509343429d684b2d0865091b3819d422b68456908a5a114a else (if k < 441 then 0x60832c105509bea137c426ba84d71a1aea126f424dc849b509362126b else 0x4281c850350a062140b42814850250a04214074280c850150a023041d)) else (if k < 443 then 0x42b58e16750a9ea153c42a76854e90a8ea151c42a368546982aea140f else (if k < 444 then 0x42c54858a50b142162742c4c858950b123069d60cb2856f50ade215ad else 0x42e9c85d35a38ea173e42e7a85cdd0b9a2162f42c5c858b50b162162b))) else (if k < 448 then (if k < 446 then 0x430ba86171a42ea184d43098860750c0e218174302a860510bbf2177d else (if k < 447 then 0x4349cd28550d0f21a1c4342a86851e4aca19ae4335af20550c3ea187c else 0x43870f2e75e58ea1bbf4375e86dfd0dafa1b3f4363ef28650d2f21a5c)) else (if k < 449 then 0x71abae3565c68aa1d7943ab2874650e5621c8d43918e30650e1e21c3a else (if k < 450 then 0x43d7887ab90f5638e9d43cfc879f10f3da1e7a43b3e876790ecea1d9c else 0x442b488565a0b52210a44212884191082b802671e3a87ced0f9c21ebe)))) else (if k < 457 then (if k < 454 then (if k < 452 then 0x44454888a181572220f4441a8882911043022e60454e05a910b522169 else (if k < 453 then 0x446b688abd1156a228f4451ae08a9111fa223d44474888e11117a222d else 0x448be89171122ca2458688d488efd11df223bd44778e0eb9c1972236b)) else (if k < 455 then 0x44a54894a582d73c42e4493e892711247a248c7084c891b11234a2468 else (if k < 456 then 0x44cbc896b512d62259d44b38e15a9129ea253c44a74894e51296a252c else 0x44e5ac1eb91387a270d60e5cc1ca9e3573c66a78c5489ab913472266e))) else (if k < 460 then (if k < 458 then 0x4505e8a0b51416228254501e8a0351406228056105489cfd139ea272f else (if k < 459 then 0x452308a45d148b2291545228c25b984b5309267905cf2099142fa285d else 0x694d48a8bd151622a264544a8a47d148f2291d452388a46d148d22919)) else (if k < 461 then 0x4566c8acd5158522b094560c8ac1585973ca2e454de8a9b1152fa2a5c else (if k < 462 then 0x6984c8b0d1161222c04716d48ada915b4a2b5a456b2d2da9159d22b39 else 0x45a5a8b4951627a2c4e4589a8b1311625a2c4a458928b121a61734c2a)))))
private def r463n488 (k : Nat) : Nat := (if k < 475 then (if k < 469 then (if k < 466 then (if k < 464 then 0x69f5cd3db9179ba2f2745d588ba71c73522e6c45cd48b9a516afa2d5d else (if k < 465 then 0x461188c1f118362304c45efe8bdf917bea2f7c45ef68bde917bca2f78 else 0x782fef05ed18d6a319d462da8c535188ea310d7807ef00ede01ba309c)) else (if k < 467 then 0x4651e8ca39c11da323f4647c8c8e9191c2320f4641c8c82919043023f else (if k < 468 then 0x468d28d1a11a27a344e468928d121a21da337f466def0afd1957a32ae else 0x46a748d4e51a8d2351960afef12fd1a4fa349e4691e8d239c21ba346e))) else (if k < 472 then (if k < 470 then 0x70f7ee1dfdc39fa377b46e968dced1b85b863b46cf48d9e11b3523668 else (if k < 471 then 0x6907e8e07d1c0ba38144701e8e01d1c023083746f7e8def91bdea37bc else 0x472bc8e5751cae2395b472b48e5651cac3497f692f6d24dd1c3fa384f)) else (if k < 473 then 0x6167ec2cdd1d37a3a6e4749e8e939a51da3a1f4743c8e8591d0a2395f else (if k < 474 then 0x476728ecdd1d9b23b1a476328ec5d1d8b30b7f476148ec251d83a3b06 else 0x4781e8f0291e04a3c086187ee2ded1dbd23b79476d48eda5a5dfa3b3a)))) else (if k < 481 then (if k < 478 then (if k < 476 then 0x61cf6c38ede6dfa3d7f47afc8f47d1e8f23d174793ee31ed1e47a3c3f else (if k < 477 then 0x47c5c8f8b51f1623e2b47c548f8a51f1423e2747c4c8f8951f1230ebf else 0x4817a900f9201ea403b4803c90075200db104c71e6e8fce51f9c23e2f)) else (if k < 479 then 0x624189057920a7351044823c90455208a2410e4820a904118882240be else (if k < 480 then 0x4857a90ab92156b928c4847c908f5211da423a4841c908352105a420a else 0x4865690ca92194a43284864e90c992192a432462718c4d218984242be))) else (if k < 484 then (if k < 482 then 0x48a9ad5431222da444b6a8089106d220aa44144865e90cb92196a432c else (if k < 483 then 0x48c6e918d5230ea461748c2ac59312306a460748c0ac58318b022457d else 0x48ed691da923b4a47686af18d5c21239b2470648cfa91975ab262463d)) else (if k < 486 then (if k < 485 then 0x49138e6131cc2424879490b292125240ca480948ede91db923b6a476c else 0x4931c92635cc863990873208925e124a424938492109227d244f2489d) else (if k < 487 then 0x4977c92eb9cdc624b7e496f692de925af24b5b496b4d6d31255f2498f else 0x49d5e939fd271fa4e1f49c1ef7431ee843dd0449b7893471268624cad)))))
private def r439n488 (k : Nat) : Nat := (if k < 463 then r439n463 k else r463n488 k)
private def r391n488 (k : Nat) : Nat := (if k < 439 then r391n439 k else r439n488 k)
private def r488n512 (k : Nat) : Nat := (if k < 500 then (if k < 494 then (if k < 491 then (if k < 489 then 0x6a0b2d4055281aa50157be9093d7927aea4f4e49e9ad7c11ef4624ebf else (if k < 490 then 0x4a23c94459288a2505f4a0bc94175282e2505b4a0b494165282c3505d else 0x4a4f2949e1a90ea52374a44ef467528b7a516e4a29e94539a88ca511f)) else (if k < 492 then 0x4a832950612a0b25414628b294da1293fa527e4a4fa949f1293da527a else (if k < 493 then 0x4a8d2951a12a25a54494a890d50652a15a54294a850950992a122541b else 0x4aa12954212a83a55064aa0a954118a8eb151962a2ae5175ca0aa546b))) else (if k < 497 then (if k < 495 then 0x4ac7a958d92b0fa561d4ac2cc59752a87a550e4aa1a954312a85a550a else (if k < 496 then 0x4ae7295ce12b97a572e4ae5a95ca52b943179d7acba959bd2b36a563f else 0x4b028c6165ebcebd7594af3e95e792bcea578e4af1a95cfd2b9f2573d)) else (if k < 498 then 0x7b232f64552ca62593c4b2589613d2c26a582f4b05a960912c0fa581d else (if k < 499 then 0x4b6d696da5ed4ea5abf4b57c96a7d2d4f39a5d4b51e96a39cd0abd91d else 0x63cbae7475ee2ea5c9f4b93a9723d2e46b9c154b77c96e79cdaea5b6e)))) else (if k < 506 then (if k < 503 then (if k < 501 then 0x4be9497ce92f9539e5d4bcd6979a52f1da5e394bc6c9786d2f0ca5e16 else (if k < 502 then 0x720dc98079300da60194bf5e97eb92fd6a5fac73f3ae7d65cf8ca5f6a else 0x4c31e9863930c6a618c7225ce44a9c893261684c23098421305f2609e)) else (if k < 504 then 0x4c6d4d4eb9e957262bf4c57c98abd3157392ae4c41e988393105a620a else (if k < 505 then 0x4cc0c995f132b6355ae7a8dcf51a9ea13264bd4c93a991b5320ea637a else 0x4ccfe999f13337a666c6ad5c9987d330e266174cc2c9983d330626607))) else (if k < 509 then (if k < 507 then 0x6304cf5eb933d7a67ae4cf3e99e79cbb52670f4ce1c99c293384bd62e else (if k < 508 then 0x4d46a9a8d18d37269074d0fe9a1f1340fa681c4d02e9a03d340626807 else 0x636d4c6ca9351fa6a3e4d47a9a8f1351da6a3a4d4729a8e1351ba6a36)) else (if k < 510 then 0x4d65c9acb5359626b2b4d6549aca5359426b274d64c9ac95359231bae else (if k < 511 then 0x4da089b17d362f26c5d4d8b89b16d362d26c594d8b0d71b9ae3526b2f else 0x4da9e9b53936a6a6d4c4da969b52936a4a6d486ba5cd74a9ae9326d14)))))
private def r512n537 (k : Nat) : Nat := (if k < 524 then (if k < 518 then (if k < 515 then (if k < 513 then 0x4dcd2d7ab9370da6e1a4dc329b85d370b26e0b4dc149b8253703a6e06 else (if k < 514 then 0x4e072f7ca937b726f6c73d5ce79b9cf3526e7b4dcf49b9e53735a6e6a else 0x4e47a9c8e9e89fa716f4e2d89c57d38ae3517b4e298d44dd384ea703d)) else (if k < 516 then 0x6a876d50dde9dfbd37b7a6769ceb939b72735e7a4fe9cabd3956a723f else (if k < 517 then 0x4eb1c9d6353ac63953f72a76e54dd3ab4275484e8d29d165aa3da7449 else 0x4ee749dce53b5fa76be4ed7a9daf1cb5fa766b4ecb69d8ed3b05a758f))) else (if k < 521 then (if k < 519 then 0x4f0ba9e1713c26358377aefe9debd3bd6a779f4ef3ae5ded3b9fa773d else (if k < 520 then 0x4f4f69e9e93d3ca7a786b57ed69fdad1fa79347b0fef60fdec1ba785f else 0x736f69edb13db527b694f6b89ed693dacb5b7b4f4fe9e9f93d3ea7a7c)) else (if k < 522 then 0x4f8349f0653e0c27c174f82c9f0553e0a31c7f638f6c70dd3dd627b9c else (if k < 523 then 0x63f7ee79ed3f3527e694fc749f8e53f1b27c1f4f83c9f0753e0e27c1b else 0x50052a00a14013a802650048c8231902427f2d4fe589fc993f92a7f24)))) else (if k < 530 then (if k < 527 then (if k < 525 then 0x5026ea04d9409aa813464298c84314017a802e5005aa00b14015a802a else (if k < 526 then 0x64608e88214105282085027ea04f9409ea813c50276a04e9409ca8138 else 0x506fea0df541be2836d6c718a0c7d418ea831c5062ea0c594186a8307)) else (if k < 528 then 0x50af2a15a942b4a851a50a32a145d428b3e40c508dea11b1420fa8416 else (if k < 529 then 0x50c98a192d43252864950c90d9831b3043660450c28a1811d2a42857a else 0x50ebca1d7543ae2875b50eb4a1d6543ac3674c6ce90a193d43272864d))) else (if k < 533 then (if k < 531 then 0x5137ea26f944dea89bc75318ea53144bda890b51034a202994022875f else (if k < 532 then 0x5160ea2c19f50628a9f51538a2a3d45463aa04514dea29b14534a8a68 else 0x75690a2de945bca8b6a516d2dae31458d28b195162ea2c59458528b09)) else (if k < 535 then (if k < 534 then 0x51afea35f546bc3ec8c7d890fb021465728c9e5191ca31f9463728c0e else 0x51f1aa3e3147b6a8f6c51ed2a3da1470e28e0c65c08fb53146c7a8d8d) else (if k < 536 then 0x522faa45f148bda917a522f2a45e1b0ceb615d6c23afbc1147cea8f9c else 0x526b8a4c3d49862930552496a4929b10aa923452448a481148bfa917e)))))
private def r488n537 (k : Nat) : Nat := (if k < 512 then r488n512 k else r512n537 k)
private def r537n561 (k : Nat) : Nat := (if k < 549 then (if k < 543 then (if k < 540 then (if k < 538 then 0x52a72a54ad4a952952964b3af90754a2fa945c5285ea50b14a12a935f else (if k < 539 then 0x52c7ea58f14b1d2960f52c18a5829930eba59d74abae95654a9da953a else 0x52e34a5c654b8c2971752e2aa5c5193aeb275964e2af98754b57a96ac)) else (if k < 541 then 0x65232fa275f40ca98be5315ca60b94c072971f52e3ca5c754b8e2971b else (if k < 542 then 0x53578a6a7d4d4e3aa5d534bea69714d2ca993f5325eca6754c87b291d else 0x65832fad75f5acbeb155377aa6eb54dcea9b6d536baa6cf54d86a9abf))) else (if k < 546 then (if k < 544 then 0x53b7ea757d4eadbac5953874a70e54e1529c296593aa70294e04b2c1d else (if k < 545 then 0x53eb8a7d6d4faca9e8f53d1ca7a354f463ae1d75c32eb8554f1c29e08 else 0x54378a82bd50572a0ad54158e82b9d0152a07a540d4a7ef14fce3af5d)) else (if k < 547 then 0x7464ca8de551b4aa35954632e88b9511daa23854456a88a191572a1be else (if k < 548 then 0x5484aa9079520e2a4165482ac91a951cfaa39e5473aa8e71d1b73a36a else 0x54afea95bd529faa52f54a3ea91b9522f2a45c6c8d4a90b952162a426)))) else (if k < 555 then (if k < 552 then (if k < 550 then 0x7cc4ca9a31531eaa63c54c70a9875530e2a61864cdcf95b9f2972a5bf else (if k < 551 then 0x552fcaa5f5549f2a93d5526eaa4b55493aa82b55036ca1a953c72a78d else 0x55418aa82d55052aa0955410aa81d55032aa0555408ca8b9951532a26)) else (if k < 553 then 0x55676aacdd559b2ab3555636aac5d558b2ab15656dcaa83d55072aa0d else (if k < 554 then 0x6dadcab1e1563436cae5586eab0d95613aac26556f6aadad55adb6b6a else 0x55c68ab85156c72ad8d55afcab5f556bdaad7855abcab57556adaad58))) else (if k < 558 then (if k < 556 then 0x6ded4ab93d57272ae4d55c98ab92d57252ae4955c90db8b9b71536e26 else (if k < 557 then 0x55f18ebcb957b72af6d55ed8abdad57b42af5e55ebaabd7157adaaf58 else 0x5637eac6f958cfab19e742fef81edf7b53ef2655f7cabef557de2af8d)) else (if k < 559 then 0x5661eacc1d5982be23f7c476f88dd595e2b28c564b8ac93159162b20c else (if k < 560 then 0x56958e92fdd23dba43b568b4ad1295a152b37f566faacd7d59aeb637f else 0x56c10ad5ed5aa5ab5496ca7ead4ad5a94ab52756a48ad2bd5a572b4ad)))))
private def r561n586 (k : Nat) : Nat := (if k < 573 then (if k < 567 then (if k < 564 then (if k < 562 then 0x5700cade7d5bcf2b79d56f1eade395bc6ba73756d1eada355b07ab60d else (if k < 563 then 0x570deae1b95c36ab86c570d6ae1a95c34ab8686d17eda1edb41dab826 else 0x7d2feae5fd5cbf2b97d5729eae5395ca6ab92f5724eae4915c87ab904)) else (if k < 565 then 0x574beae9795d2daba59574b0ae93d5d272ba4b57492ae921b51bbe9bf else (if k < 566 then 0x576b6aed65b5bfabb0b5760eaec155d5fababe5751eaea39d51fbaa37 else 0x65a7eaf1e55e3c2bc2957850af09d5e04abc085780ecb0ed5dbdabb79))) else (if k < 570 then (if k < 568 then 0x57a7caf4f55e9e2bd3b57a74af4e55e9c2bd3757a6caf4d55e9a32dbf else (if k < 569 then 0x57e36afc695f8cabf1857e2eafc595f8aabf1465efecbded5f072bd3f else 0x66318cc421d8262c04b58092b00ed601cac03457e3eafc795f8eabf1c)) else (if k < 571 then 0x5825eb04b96096ac12c58256b04a96094ac1285824eb04996092ac124 else (if k < 572 then 0x58438b086d610d2c21958430b085d610b2c21558428cc931992433204 else 0x588f2b11e1ba463744c6e818b0eb16187ac30c58614b087d610f2c21d)))) else (if k < 579 then (if k < 576 then (if k < 574 then 0x6ea10b14ed629d2c53958a6cb14d1623fac47e588fab11f1623dac47a else (if k < 575 then 0x58c6ab183d63062c60658c0aed53162b5ac56a58ad2b152d62a52c549 else 0x58e68b1c296384ac70466e18b19b1632fac65c6ec90b18fd631e2c636)) else (if k < 577 then 0x5915eb22b1dc462c85b590b4b212d64253b74858e94b1d25639d2c739 else (if k < 578 then 0x5935cb267d64cf2c93f5927cb24e9649cac90e59214b2425645fac8bc else 0x77498b29ad6534aca5b594b2de9216525aca496f410de811fcc62c9af))) else (if k < 582 then (if k < 580 then 0x59818b30199e062cb8f5971cb2e3565c63bb0c77610eec11659c2cb08 else (if k < 581 then 0x59d7ab3ab5674eace3d59c1aff6316637acc6c5987eb30f1661b2cc0f else 0x59eb8b3d6d67acb7f4859e9cb3d3167a5b7f086fe08ff931ff243fe04)) else (if k < 584 then (if k < 583 then 0x5a02effc2167df2cfbc59f3cb3e71dfa62cf6e59ed8b3dad67b4acf5e else 0x5a2deb45b968b62d1695a2beb4565b8acbb0155a0f2b41e1680cad018) else (if k < 585 then 0x6e63adcc65b98aad3145a608fca75692fad25e7e33ab467d68cf2d19c else 0x5a86ab50d19a4eb345d5a69eb4d3969a6ad34c5a696b4d2969a4ad348)))))
private def r537n586 (k : Nat) : Nat := (if k < 561 then r537n561 k else r561n586 k)
private def r488n586 (k : Nat) : Nat := (if k < 537 then r488n537 k else r537n586 k)
private def r391n586 (k : Nat) : Nat := (if k < 488 then r391n488 k else r488n586 k)
private def r586n610 (k : Nat) : Nat := (if k < 598 then (if k < 592 then (if k < 589 then (if k < 587 then 0x5aa2ccd5656a1fad43e5a87ab50f16a1dad43a5a872b50e16a1bad436 else (if k < 588 then 0x5ac0eb58196b02b36155aaf2b55a5bacead5295aa4eb54996a8cad517 else 0x5acd8b597d6b2e3765d6ecb2b587d6b0e2d6175ac2cb58556b07ad60c)) else (if k < 590 then 0x5aef2b5de16b94ad7285ae4eb5c256b842d70766e32fd8756b3fad66f else (if k < 591 then 0x5b25eb64b96c94ad90f5b21cce465fc0ead87f5b0f8b617dbc2ebb715 else 0x5b618fe975fd2cbfa155b53ab6a356d36ada5d5b45ab68756ccfad99e))) else (if k < 595 then (if k < 593 then 0x5b97ab72f1de2ebbc1d5b8f6b71ad6e15adc0b7f632b6c796d8e2db0e else (if k < 594 then 0x67c2ab76bd6ed72ddad5bb58ef675de8cadd2a5ba34b74296e5fadcbe else 0x5bf1cb7e31df8aadf6e5bed8b7da56fb42df5c5beb2b7d616f0cade09)) else (if k < 596 then 0x5c294ec0b9703dae0785c096b8121b8172e01b5c030b805d700a2df9e else (if k < 597 then 0x5c53cb8a75714e3b26e764d4ec8997124ae1bf5c35eec6b970a7ae14b else 0x5c75ab8e3d71c6bb32a5c63eb8c75718d2e3185c61ab8c2971842e29f)))) else (if k < 604 then (if k < 601 then (if k < 599 then 0x7eb5cfd5a972df2e5ae5cafcb953972972e51e5c97eb923dda173f36e else (if k < 600 then 0x5cef8b9d3173962e70c5ccfeb99f5730fae61d5cc2eb983d7306ae607 else 0x5d06eba0d9741aae8346715cce1b99c173f72e7ee54fdc9973d62e78c)) else (if k < 602 then 0x5d25eba4b574952e90a5d07eba0f9741eae83c5d076ba0e9741cae838 else (if k < 603 then 0x5d496ba9217515aea285d448ba86d750c2ea14674d4fe5b974d7ae9ad else 0x5da0cff1b9763faec7d5d85ebb0b57613aec0f5d80ecf0a99d933ba2e))) else (if k < 607 then (if k < 605 then 0x6fcd4bb8557702aed6f5dadcbb5b576b5aed6a5dad0df6b976932ed16 else (if k < 606 then 0x5de9abbd2d77a42ee5f5dcbcbb975772e2ee5b5dcb4bb965772c37e6e else 0x5e2b6bc569f85fbf07f5e17ebc23d783faf03f5e03ebbef577c6bbf2e)) else (if k < 608 then 0x5e634bcc61f93daf25e5e4bafc4ed78df2f1bc5e35cbc6b178af2f15c else (if k < 609 then 0x5e97cbd2f17a472f48c7687ebceb579d62f38d5e718ecced798eaf31c else 0x5ea74bd4dd7a95af52a5ea4ecd6fd7a8daf51a5ea2ecd5fd9abdbf43b)))))
private def r610n635 (k : Nat) : Nat := (if k < 622 then (if k < 616 then (if k < 613 then (if k < 611 then 0x5ed3abda71db3fbb67b76c6ebd9e57b2caf6395ec32ed6fd7abdaf53b else (if k < 612 then 0x6f0feedced7bbd2f7785ee74bdce17b9baf72a5ee50bdc9d7b4faf69e else 0x5f17abe2f17c56af8ac5f0fabe1f17c3daf87a5f0babe1717c2daf85a)) else (if k < 614 then 0x5f430be5bd7cb72f96d5f2d8be5ad7cb52f9695f2d0de6fd7c9b2f926 else (if k < 615 then 0x5f690decfdbd9db7b375f668bec51dd1fafa585f456be8a17d12afa1b else 0x5f86ebf0b57e162fc276797ebed3d7da72fb4d5f698bed2d7da52fb49))) else (if k < 619 then (if k < 617 then 0x5fc34cf9fd7e972fd2d5fa3cbf4759ebdbfc375f8fabf1f17e1eafc3c else (if k < 618 then 0x5fe10bfc1d7f832ff055fe08cfcfd9f9db3f3777d7ebf8ed7f1d2fe1b else 0x60014c00258003b00066000abfc3d7f872ff0d5fe18bfc2d7f852ff09)) else (if k < 620 then 0x60474c08e181173022a60450c088d80a2b012560248c003d80073000d else (if k < 621 then 0x60828c0df181ae3033c60658c0bbd8157b02ae6051ec0a3981453023e else 0x60abcc157582ad305576083ec1079820e3041b60834c1061820bb0416)))) else (if k < 628 then (if k < 625 then (if k < 623 then 0x60c52c17bd82efb05de60b5ec16b982d6b057f60afcc15f582bd3055f else (if k < 624 then 0x60f1ac1e2983973072d60e54c1ca1834fb069e60d38c19e58324b0639 else 0x610b4c20e9841bb083561054c209d8412b082360fbcc1eb983d6b078e)) else (if k < 626 then 0x61646c29e9852d30a57612dec25b584b63096b612d2c25a1849b3087a else (if k < 627 then 0x61870c2fbd85bfb0b7e6169ec2d3985a3b0b3e61668c2cbd859730b24 else 0x61c56c362986bd30d7861a94c352186a3b0cdf6191ec3235861fb0c3d))) else (if k < 631 then (if k < 629 then 0x6219ec41bd88363104f62098c411987efb0ebe61d7ac3af1872db0e4b else (if k < 630 then 0x626b0c4ce18994312cf6245ec48b18907b120c62404c45158882b1104 else 0x62a34c54618a8bb151662a28c51658a24b14456271ec4e3989c6b1368)) else (if k < 633 then (if k < 632 then 0x62c4cc58958b123160d62c18c58198b02b160262a3ec54798a8e3151b else 0x62d9ac59b58b363165d62cb8c59598b26b164c62c8cc59158b16b162c) else (if k < 634 then 0x630d2c61658c2b318296304cc60958befb179f62f3ac5cbd8b96b1729 else 0x6375ec6eb58dd631b5a63694c6ce98d8531abe6353cc69798d273192f)))))
private def r586n635 (k : Nat) : Nat := (if k < 610 then r586n610 k else r610n635 k)
private def r635n659 (k : Nat) : Nat := (if k < 647 then (if k < 641 then (if k < 638 then (if k < 636 then 0x63c4cc78958e9cb1d35638fcc71f58e3e31c7a638f2c71e18e13b1c07 else (if k < 637 then 0x6411cc8235903431fbc63dbec79bd8f36b1e5f63cbac79598f17b1e2d else 0x64668c8c519189b230464602c8ab991073220a642d8c84f1908e3208f)) else (if k < 639 then 0x64b7ac967592cdb254d64a96c9525924d3246a648d2c91299224b2446 else (if k < 640 then 0x64eb0c9cd59382b26de64cdcc99b5931f3263d64c6cc9879930eb2616 else 0x65232ca1a994253284665014ca01994023275f64ebcc9d7193adb275a))) else (if k < 644 then (if k < 642 then 0x65448ca77994df329bd6535aca67994ceb299b65272ca479948db291a else (if k < 643 then 0x6566ccac39958332b046545eca8b5951632a2b65452ca8a19513b2a25 else 0x6587acb0ed961cb2c1e6583acb06d960d32c19656dccad3995a332b3e)) else (if k < 645 then 0x65adecb53d968fb2d0f659bccb2f9965eb2cad65956cb275964db2c3e else (if k < 646 then 0x660b8cc15997bf32f7d65ef8cbde997bcb2f7865c68cb81196d7b2d9f else 0x66492cc891990a3318f6631ccc63598bc33168662b0cc4a1988c3306c)))) else (if k < 653 then (if k < 650 then (if k < 648 then 0x668daccd9d9993b33266660eccc1999813324f6649ccc9359925b324a else (if k < 649 then 0x66b36cd5fd9abe3357966abecd5719aadb355966aaecd2f59a56b347d else 0x66c2acd8499b063360666c0acd8099b00b35cf66b7ecd6f19acfb359c)) else (if k < 651 then 0x66e1ecdc2d9b84b370166cd8cd9719b2b3362c66c4ccd8959b0e33616 else (if k < 652 then 0x6713cce1f99c2f3381e6701ccdef19bcfb379c66e3ecdc719b8db3719 else 0x674cece6b19cce3399a67252ce4719c8d3391967214ce4259c81338be))) else (if k < 656 then (if k < 654 then 0x6781ecf0319e05b3c0a67804cec959d8b33aab674f6ce9e99d35b3a6a else (if k < 655 then 0x67c2ecf8559e67b3cbf67978cf2bd9e5633cab6785ecf0b19e15b3c2a else 0x67e7acfcf19f9d33f3967e70cfcd99f9ab3f3467cfecf97d9f2bb3e1f)) else (if k < 657 then 0x682b4d0561a0ab3411a68230d0459a08ab410a68210d0419a082b3f3e else (if k < 658 then 0x686bed0d75a1adb429f6853cd0a71a134b423968412d0629a0b534168 else 0x68876d10e9a21c3443668816d1029a2043440668806d0f7da1dfb43bd)))))
private def r659n684 (k : Nat) : Nat := (if k < 671 then (if k < 665 then (if k < 662 then (if k < 660 then 0x68a9ad152da2a53454968a68d1451a255b448b68914d11ada23534468 else (if k < 661 then 0x6902ad204da38e3470d68e18d1c05a35e3468f68d18d1a2da2a7b454e else 0x6922ed241da46fb486d690bed2175a41fb483d6906cd20d5a40fb4816)) else (if k < 663 then 0x69474d28d9a51ab4a1b69434d2859a50ab4a13692fad25f1a4bcb4978 else (if k < 664 then 0x69714d2dbda5b634b6b696d4d2da1a555b4a6b694d4d296da52d34a3b else 0x6984ed3095a61234bcf6977ed2ef1a5d7b4bac69756d2e3da5c634b8b))) else (if k < 668 then (if k < 666 then 0x69d58d3a35a74634e8a69aded35b1a617b4c2d69858d30ada614b4c28 else (if k < 667 then 0x6a0b4d4161a81ab500569f7cd3e39a7af34f3e69e3cd3c39a766b4ead else 0x6a22ed4451a889b510b6a212d441da881b51016a0bed4179a82e3505b)) else (if k < 669 then 0x6a41ad466da8bdb51796a296d4525a8a3b513b6a272d44d1a88db5119 else (if k < 670 then 0x6a816d5025aa03b54046a806d5005a9d73539e6a734d49f5a926b523d else 0x6a8f6d51e5aa25b54496a876d50ddaa1a3541b6a832d505daa0a35413)))) else (if k < 677 then (if k < 674 then (if k < 672 then 0x6ad34d5939ab263564a6ac92d5739aad7355ac6aa1cd5431aa853549b else (if k < 673 then 0x6b02ed604dabc7b578e6af1ad5ce1ab8c356ce6ad5cd5ab1ab4f3569c else 0x6b698d6d2dada4b5b476b53ed693dad0fb5a0f6b27cd61f9ac1bb581e)) else (if k < 675 then 0x6ba4ad7491ae36b5c6c6b8d2d71a1adde35b9c6b736d6df1adbdb5b79 else (if k < 676 then 0x6bd7cd7ab9af55b5e9e6bd36d7a69ae97b5d2d6ba58d74adae94b5d27 else 0x6c6b0d8d5db10b361ad6c2fad85b5b09eb609f6c072d7d29af8535f04))) else (if k < 680 then (if k < 678 then 0x6c914d91a9b2343645a6c8b0d8f3db1c63637f6c6f8d8de1b1afb635c else (if k < 679 then 0x6cc16d9829b304b66076cc0cd9815b2e7b658f6cb18d94fdb29e36538 else 0x6d178da1adb42db681b6ce9ed9d39b3a5b674a6ce68d983db3073660d)) else (if k < 682 then (if k < 681 then 0x6d6d0dad9db53c36a586d470da8ddb51ab69ef6d27eda4f9b45f368bd else 0x6d71edae39b5c636b7f6d6fcdadf1b5bd36b786d6dedadb9b5b636b6a) else (if k < 683 then 0x6dad8db579b6ae36d566d9dedb2bdb65736bef6d79edaf39b5d7b6bac else 0x6deacdb8bdb716b6e2c6dc56db8a5b71436e276dc4adb891b6e736d6e)))))
private def r635n684 (k : Nat) : Nat := (if k < 659 then r635n659 k else r659n684 k)
private def r586n684 (k : Nat) : Nat := (if k < 635 then r586n635 k else r635n684 k)
private def r684n708 (k : Nat) : Nat := (if k < 696 then (if k < 690 then (if k < 687 then (if k < 685 then 0x6e24adc379b8173702d6e01cdc035b80136f8a6ded4dbda1b7ad36f58 else (if k < 686 then 0x6e638dcc6db98d373186e62edcc59b98a371796e2b2dc55db894b7127 else 0x6eb3add63dbac6b75896ea1edd435ba84b75086e8f8dd0b1b98fb731e)) else (if k < 688 then 0x6ed3adda39bb46b765e6ecbadd961bb273764d6ec92dd921bb22b759f else (if k < 689 then 0x6f08ede115bc07b780d6f00ede015bc02377df6ee1eddc35bb6f3769e else 0x6f37cde6f5bcde3792b6f216de37dbc3fb787d6f0bede175bc27b784d))) else (if k < 693 then (if k < 691 then 0x6f66adecd1bd3c37a486f48ede8a1bd13b7a246f410de81dbd0237a02 else (if k < 692 then 0x6fab4df529be77b7c8f6f91cdecf9bd9eb7b3c6f674dece5bd9c37b36 else 0x6fe08dfc09bf37b7e6d6fcd8df9adbf34b7e686fb5edf6b5bed637d7a)) else (if k < 694 then 0x6feb2dfd61bfa4b7f486fe8adfca5bf9437f256fe48dfc25bf8437f05 else (if k < 695 then 0x702dae05b1c0b5381697029ae0531c0a5381497028ce00b5c00b37f89 else 0x70476e08e9c1163822b70454e088dc0e6b81ad70358e0675c0ce3819a)))) else (if k < 702 then (if k < 699 then (if k < 697 then 0x70858e109dc212384237077ce0e79c19f3831e70578e0ab1c155b823c else (if k < 698 then 0x70ad6e15a9c2b4b8567708f8e11b1c233b844c70878e10ddc21b38434 else 0x70c76e16f5c2d6b85ab70b3ae166dc2cd3857d70af6e15e9c2bcb856d)) else (if k < 700 then 0x71016e2029c404b88077100ce2015c3d7b879f70edee1d3dc397b871f else (if k < 701 then 0x7151ee2a39c546b8a78714d0e28e1c51438a1871292e203dc4073880d else 0x716f8e2dedc5bd38b6c716d6e2da9c5b3b8b4c71696e2d29c5a3b8b46))) else (if k < 705 then (if k < 703 then 0x71892e30e5c61bb8c3471836e3065c60bb8c1471826e2ef1c5d638bab else (if k < 704 then 0x71c94e3925c72338d5f71abce3571c6adb8d5a71ab0e34d5c692b8c79 else 0x71d9ae3ab5c75638e9d71d38e3a69c736b8e6c71cd4e39a5c726b8e4c)) else (if k < 706 then 0x7219ce41f9c83e3906e720d8e419dc7beb8f3d71e6ee3c75c78bb8f13 else (if k < 707 then 0x72518e4a2dc9453912f7225ae44b1c895b912972250e449dc892b9124 else 0x728aee5071ca0bb941572634e4b39c95f392bc7255ce4ab1c955b928e)))))
private def r708n733 (k : Nat) : Nat := (if k < 720 then (if k < 714 then (if k < 711 then (if k < 709 then 0x72c3ee54f9ca9e3953a72a70e54d9ca9a394cd728fae51f1ca2eb945c else (if k < 710 then 0x72ed6e5da9cbb3b975b72eb4e5d5dcbab3971b72e2ee5c59cb57b968f else 0x7320ee6419cc82b984f7309ce6135cc25b984a73092e5eadcbbdb977a)) else (if k < 712 then 0x736aee6b35cd2eb9a5c73438e6855cc87b990e7321ae642dcc8539909 else (if k < 713 then 0x73778e6e35cdc639b8b736fae6df1cdbdb9b78736bae6d71cdadb9b58 else 0x73cd6e79a9cf33b9e5e73cbae796dcf2b39c5873830e7055cde6b9bbd))) else (if k < 717 then (if k < 715 then 0x73dbce7af9cf5eb9eae73d5ae7aadcf3f39e7d73cf6e79e9cf3739e6d else (if k < 716 then 0x742fee85f9d057ba0ad740f4e8169d01d39f9f73f3ce7e71cfbcb9f69 else 0x746d6e8da5d1b43a3367460ce8a39d1173a2287441ce8821d1013a1ef)) else (if k < 718 then 0x74a8ee9515d25f3a4bd74978e916dd225ba42b74816e8dbdd1b6ba36c else (if k < 719 then 0x74b12e95f5d2bcba57874abee9575d2acba55874a9ee9535d2a4ba548 else 0x752b8ea239d39bba72774e46e98e5d314ba62374b3ee9675d2c7ba58d)))) else (if k < 726 then (if k < 723 then (if k < 721 then 0x7547aea8ddd51abaa347541eea835d503baa0575408ea80dd4ce3a97c else (if k < 722 then 0x7569cead21d5a3baadf754faea97dd52ebaa4f7549aea91dd522baa3f else 0x758b2eb15dd61cbac3575852eb095d5c7bab8e756feeadf9d5bc3ab4f)) else (if k < 724 then 0x75e08eb87dd70e3ae1b75c30eb85dd70a3adde75a5aeb435d6813ac79 else (if k < 725 then 0x75fbcebd79d7aebaf4e75e9aebd15d796baf2575e48ebc39d786baf05 else 0x7609cec131d822bb02e76058ec095d8123b01e76038ec055d80a3b012))) else (if k < 729 then (if k < 727 then 0x763deec6f9d8d7bb1ae76356ec57dd8af3b15b762b4ec339d82f3b05c else (if k < 728 then 0x76714ecce9d995bb32a76650ecc8dd937bb26d764d6ec9a5d91b3b216 else 0x76ab6ed561daa7bb54c76a8aed3bdda1f3b42f7685ced08dd9d5bb38b)) else (if k < 731 then (if k < 730 then 0x76cf2ed9e1db13bb61776b9eed6fddade3b58f76b18ed62ddaafbb55c else 0x76e8aedce1db9abb73476e36edc61db8a3b71376cfced9f5db3e3b67a) else (if k < 732 then 0x77314ee569dcac3b94a7728aee231dc45bb78b76eb6edd61dba5bb748 else 0x7759cee93ddd273ba3f7747cee8f1dd1a3ba2f7745cee8b1dd123ba23)))))
private def r684n733 (k : Nat) : Nat := (if k < 708 then r684n708 k else r708n733 k)
private def r733n757 (k : Nat) : Nat := (if k < 745 then (if k < 739 then (if k < 736 then (if k < 734 then 0x7797aef2b5de46bbc4d7787aef0b5dd873bb0d77614eec25dd833bb05 else (if k < 735 then 0x77e48efc79df8e3bf1577e28efc49df5fbbe5f77cb6ef67ddece3bd39 else 0x78072f00d9e01abbfce77ebcefd71dfa73bf4c77e8aefcb9df963bf25)) else (if k < 737 then 0x782fcf05f5e0be3c17a782f2f05e1e093bc1177820ef00f9e01ebc03a else (if k < 738 then 0x7851ef0a39e145bc26f784dcf09ade1343c24f7849cf092de1243c246 else 0x7885cf10ade207bc40e78816f1021e2013c35f7863ef0bbde15fbc2be))) else (if k < 742 then (if k < 740 then 0x78e8af1abde3563c64a78c14f1559e292bc5167897ef12f9e245bc42f else (if k < 741 then 0x79024f1e79e3c4bc76978ed0f1d79e3acbc75878eacf1d39e3a4bc748 else 0x79290f2515e437bc86e790bef2179e42b3c82e7904cf2095e40fbc815)) else (if k < 743 then 0x7945ef28b9e515bca297943ef2879e50dbca1979424f2625e4acbc949 else (if k < 744 then 0x7981ef3015e6023cc017977af2e35e596bcb0d795def2af9e54f3ca9b else 0x79b7cf362de6b73cd6b79ad0f353de6a73cd4b79a90f3519e627bcc14)))) else (if k < 751 then (if k < 748 then (if k < 746 then 0x79eb8f3c71e744bce2979c50f3865e70c3ce1279c12f3809e700bcdbf else (if k < 747 then 0x7a31af44fde89ebd1387a114f41e9e83c3d04a7a090f411de7de3cf9c else 0x7a514f49fde93f3d27a7a4f0f493de9273d24a7a3bef467de8cebd18f)) else (if k < 749 then 0x7a8d2f51a1ea1b3d3be7a77af4d6de995bd2ef7a55ef4ab9e947bd28e else (if k < 750 then 0x7ac9cf5935eb22bd62e7ac5af5895eb123d5247a8def51b5ea363d46b else 0x7af34f5dfdebbf3d77a7aef2f5d7debaf3d75d7aeb4f5b79eb2f3d65d))) else (if k < 754 then (if k < 752 then 0x7b05ef60b9ec13bd8237afdef5f7debd7bd7ae7af5af5e7debcf3d79d else (if k < 753 then 0x7b1bcf61f9ec3ebd85f7b0bcf6175ec2bbd83f7b07cf60f5ec1bbd835 else 0x7b672f6ce1ed4ebda8d7b512f647dec8f3d91b7b234f645dec8b3d8ef)) else (if k < 755 then 0x7bc78f78b1ee87bdd0d7ba16f7425ee83bdd057b8baf7135ee22bdb89 else (if k < 756 then 0x7c35ef84bdf095be12a7bf14f7d29efa43df2a7be50f7c91ef563de9c else 0x7c628f8c11f180be23e7c47af88f1f11d3e2397c470f88d9f11abe234)))))
private def r757n782 (k : Nat) : Nat := (if k < 769 then (if k < 763 then (if k < 760 then (if k < 758 then 0x7c838f9069f2063e40a7c802f8dfdf1bebe34f7c69af8d31f1a3be317 else (if k < 759 then 0x7cc2ef9859f3093e57e7ca9cf9479f2873e4cd7c95af92b1f216be42c else 0x7cef4f9da9f33fbe67d7ccdef99b5f333be62f7cc5af989df3133e61f)) else (if k < 761 then 0x7d2fefa5f5f4b6be89e7d138fa1a5f424be8297d012f9efdf3d7be77f else (if k < 762 then 0x7d59afaaf5f55e3ea1f7d43afa871f506bea0c7d3befa6f5f4d7be9ad else 0x7d850fb061f5afbeb5e7d6b8fad6df5ad3eb587d64afac15f56fbeacf))) else (if k < 766 then (if k < 764 then 0x7db5afb5b5f6b63ed4d7da98fb529f6a33ec8f7d91cfb235f63c3ec68 else (if k < 765 then 0x7de54fbc99f7923ef1a7de2cfbc51f7893ef0a7de08fbc05f705bedcd else 0x7e33afc66df89f3f13b7e272fc479f88dbf09f7e11efc1bdf7a53ef46)) else (if k < 767 then 0x7e60cfcc0df95ebf29d7e536fc9f5f93dbf2797e3bcfc6f9f8debf19e else (if k < 768 then 0x7e97cfd0f9fa1dbf37e7e6f8fcdb1f99e3f3377e66cfcc39f9863f307 else 0x7ec2cfd839fb06bf60c7ec0cfd6bdfad6bf5ac7eaf4fd4e9fa8d3f50a)))) else (if k < 775 then (if k < 772 then (if k < 770 then 0x7ee5afdcb1fb95bf7297ee50fdc9dfb92bf7247edbcfd9b5fb363f61e else (if k < 771 then 0x7f2d8fe5a5fcb43f8cd7f0fafe0f5fc1bbf81d7f02efe035fc03bf72f else 0x7f4b4fe961fd1abfa057f33cfe675fcce3f98e7f31afe625fcb73f96d)) else (if k < 773 then 0x7f8ceff0f9fe1e3fc367f81cff01dfe033fb197f4befe979fd2e3fa5b else (if k < 774 then 0x7fe30ffc59ff833fe4f7fc9aff92dff24bfe347fc28ff339fe3f3fc7c else 0x808330105e02094040f80815010160200c040080a00ffe25ffb4bff68))) else (if k < 778 then (if k < 776 then 0x80877010e2021b4043080859010a20213404248084701086020e4041b else (if k < 777 then 0x808ad011560229c04508089f011360225404488088d0110a021f4043d else 0x808f9011e6023bc0475808e5011be02374046b808c901186022f40458)) else (if k < 780 then (if k < 779 then 0x809410127e024f4049a80929012460246404898090f0121a024240480 else 0x8098b013120261c04bd80971012de0259c04b28095b012ae0255404a5) else (if k < 781 then 0x809dd013a60274404e7809c501376026e404d9809ad0134e0267404cb else 0x404ff809f5013d20278c04f0)))))
private def r733n782 (k : Nat) : Nat := (if k < 757 then r733n757 k else r757n782 k)
private def r684n782 (k : Nat) : Nat := (if k < 733 then r684n733 k else r733n782 k)
private def r586n782 (k : Nat) : Nat := (if k < 684 then r586n684 k else r684n782 k)
private def r391n782 (k : Nat) : Nat := (if k < 586 then r391n586 k else r586n782 k)
private def r0n782 (k : Nat) : Nat := (if k < 391 then r0n391 k else r391n782 k)
private def routePack (k : Nat) : Nat := r0n782 k
private def initial (i : Nat) := route given (((routePack (i/12)) >>> (19*(i%12))) % 524288)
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


private def routeOK (i : Nat) := if i < 9377 then (initial i).mask == get i else true
private def scan (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => p lo
  | n+1 => scan p lo n && scan p (lo+2^n) n
private theorem fromScan (p : Nat → Bool) (lo n : Nat) (ok : scan p lo n = true) :
    span (fun i => p i = true) lo n := by
  induction n generalizing lo with
  | zero => exact ok
  | succ n ih =>
    change (scan p lo n && scan p (lo+2^n) n) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact ⟨ih _ ok.1,ih _ ok.2⟩
private theorem pad (lo n : Nat) (h : 9377 ≤ lo) : span (fun i => routeOK i = true) lo n := by
  induction n generalizing lo with
  | zero => simp [span,routeOK,Nat.not_lt_of_ge h]
  | succ n ih => exact ⟨ih _ h,ih _ (Nat.le_trans h (Nat.le_add_right lo _))⟩
private theorem checked0 : span (fun i => routeOK i = true) 0 5 := fromScan routeOK 0 5 (by decide +kernel)
private theorem checked32 : span (fun i => routeOK i = true) 32 5 := fromScan routeOK 32 5 (by decide +kernel)
private theorem checked64 : span (fun i => routeOK i = true) 64 5 := fromScan routeOK 64 5 (by decide +kernel)
private theorem checked96 : span (fun i => routeOK i = true) 96 5 := fromScan routeOK 96 5 (by decide +kernel)
private theorem checked128 : span (fun i => routeOK i = true) 128 5 := fromScan routeOK 128 5 (by decide +kernel)
private theorem checked160 : span (fun i => routeOK i = true) 160 5 := fromScan routeOK 160 5 (by decide +kernel)
private theorem checked192 : span (fun i => routeOK i = true) 192 5 := fromScan routeOK 192 5 (by decide +kernel)
private theorem checked224 : span (fun i => routeOK i = true) 224 5 := fromScan routeOK 224 5 (by decide +kernel)
private theorem checked256 : span (fun i => routeOK i = true) 256 5 := fromScan routeOK 256 5 (by decide +kernel)
private theorem checked288 : span (fun i => routeOK i = true) 288 5 := fromScan routeOK 288 5 (by decide +kernel)
private theorem checked320 : span (fun i => routeOK i = true) 320 5 := fromScan routeOK 320 5 (by decide +kernel)
private theorem checked352 : span (fun i => routeOK i = true) 352 5 := fromScan routeOK 352 5 (by decide +kernel)
private theorem checked384 : span (fun i => routeOK i = true) 384 5 := fromScan routeOK 384 5 (by decide +kernel)
private theorem checked416 : span (fun i => routeOK i = true) 416 5 := fromScan routeOK 416 5 (by decide +kernel)
private theorem checked448 : span (fun i => routeOK i = true) 448 5 := fromScan routeOK 448 5 (by decide +kernel)
private theorem checked480 : span (fun i => routeOK i = true) 480 5 := fromScan routeOK 480 5 (by decide +kernel)
private theorem checked512 : span (fun i => routeOK i = true) 512 5 := fromScan routeOK 512 5 (by decide +kernel)
private theorem checked544 : span (fun i => routeOK i = true) 544 5 := fromScan routeOK 544 5 (by decide +kernel)
private theorem checked576 : span (fun i => routeOK i = true) 576 5 := fromScan routeOK 576 5 (by decide +kernel)
private theorem checked608 : span (fun i => routeOK i = true) 608 5 := fromScan routeOK 608 5 (by decide +kernel)
private theorem checked640 : span (fun i => routeOK i = true) 640 5 := fromScan routeOK 640 5 (by decide +kernel)
private theorem checked672 : span (fun i => routeOK i = true) 672 5 := fromScan routeOK 672 5 (by decide +kernel)
private theorem checked704 : span (fun i => routeOK i = true) 704 5 := fromScan routeOK 704 5 (by decide +kernel)
private theorem checked736 : span (fun i => routeOK i = true) 736 5 := fromScan routeOK 736 5 (by decide +kernel)
private theorem checked768 : span (fun i => routeOK i = true) 768 5 := fromScan routeOK 768 5 (by decide +kernel)
private theorem checked800 : span (fun i => routeOK i = true) 800 5 := fromScan routeOK 800 5 (by decide +kernel)
private theorem checked832 : span (fun i => routeOK i = true) 832 5 := fromScan routeOK 832 5 (by decide +kernel)
private theorem checked864 : span (fun i => routeOK i = true) 864 5 := fromScan routeOK 864 5 (by decide +kernel)
private theorem checked896 : span (fun i => routeOK i = true) 896 5 := fromScan routeOK 896 5 (by decide +kernel)
private theorem checked928 : span (fun i => routeOK i = true) 928 5 := fromScan routeOK 928 5 (by decide +kernel)
private theorem checked960 : span (fun i => routeOK i = true) 960 5 := fromScan routeOK 960 5 (by decide +kernel)
private theorem checked992 : span (fun i => routeOK i = true) 992 5 := fromScan routeOK 992 5 (by decide +kernel)
private theorem checked1024 : span (fun i => routeOK i = true) 1024 5 := fromScan routeOK 1024 5 (by decide +kernel)
private theorem checked1056 : span (fun i => routeOK i = true) 1056 5 := fromScan routeOK 1056 5 (by decide +kernel)
private theorem checked1088 : span (fun i => routeOK i = true) 1088 5 := fromScan routeOK 1088 5 (by decide +kernel)
private theorem checked1120 : span (fun i => routeOK i = true) 1120 5 := fromScan routeOK 1120 5 (by decide +kernel)
private theorem checked1152 : span (fun i => routeOK i = true) 1152 5 := fromScan routeOK 1152 5 (by decide +kernel)
private theorem checked1184 : span (fun i => routeOK i = true) 1184 5 := fromScan routeOK 1184 5 (by decide +kernel)
private theorem checked1216 : span (fun i => routeOK i = true) 1216 5 := fromScan routeOK 1216 5 (by decide +kernel)
private theorem checked1248 : span (fun i => routeOK i = true) 1248 5 := fromScan routeOK 1248 5 (by decide +kernel)
private theorem checked1280 : span (fun i => routeOK i = true) 1280 5 := fromScan routeOK 1280 5 (by decide +kernel)
private theorem checked1312 : span (fun i => routeOK i = true) 1312 5 := fromScan routeOK 1312 5 (by decide +kernel)
private theorem checked1344 : span (fun i => routeOK i = true) 1344 5 := fromScan routeOK 1344 5 (by decide +kernel)
private theorem checked1376 : span (fun i => routeOK i = true) 1376 5 := fromScan routeOK 1376 5 (by decide +kernel)
private theorem checked1408 : span (fun i => routeOK i = true) 1408 5 := fromScan routeOK 1408 5 (by decide +kernel)
private theorem checked1440 : span (fun i => routeOK i = true) 1440 5 := fromScan routeOK 1440 5 (by decide +kernel)
private theorem checked1472 : span (fun i => routeOK i = true) 1472 5 := fromScan routeOK 1472 5 (by decide +kernel)
private theorem checked1504 : span (fun i => routeOK i = true) 1504 5 := fromScan routeOK 1504 5 (by decide +kernel)
private theorem checked1536 : span (fun i => routeOK i = true) 1536 5 := fromScan routeOK 1536 5 (by decide +kernel)
private theorem checked1568 : span (fun i => routeOK i = true) 1568 5 := fromScan routeOK 1568 5 (by decide +kernel)
private theorem checked1600 : span (fun i => routeOK i = true) 1600 5 := fromScan routeOK 1600 5 (by decide +kernel)
private theorem checked1632 : span (fun i => routeOK i = true) 1632 5 := fromScan routeOK 1632 5 (by decide +kernel)
private theorem checked1664 : span (fun i => routeOK i = true) 1664 5 := fromScan routeOK 1664 5 (by decide +kernel)
private theorem checked1696 : span (fun i => routeOK i = true) 1696 5 := fromScan routeOK 1696 5 (by decide +kernel)
private theorem checked1728 : span (fun i => routeOK i = true) 1728 5 := fromScan routeOK 1728 5 (by decide +kernel)
private theorem checked1760 : span (fun i => routeOK i = true) 1760 5 := fromScan routeOK 1760 5 (by decide +kernel)
private theorem checked1792 : span (fun i => routeOK i = true) 1792 5 := fromScan routeOK 1792 5 (by decide +kernel)
private theorem checked1824 : span (fun i => routeOK i = true) 1824 5 := fromScan routeOK 1824 5 (by decide +kernel)
private theorem checked1856 : span (fun i => routeOK i = true) 1856 5 := fromScan routeOK 1856 5 (by decide +kernel)
private theorem checked1888 : span (fun i => routeOK i = true) 1888 5 := fromScan routeOK 1888 5 (by decide +kernel)
private theorem checked1920 : span (fun i => routeOK i = true) 1920 5 := fromScan routeOK 1920 5 (by decide +kernel)
private theorem checked1952 : span (fun i => routeOK i = true) 1952 5 := fromScan routeOK 1952 5 (by decide +kernel)
private theorem checked1984 : span (fun i => routeOK i = true) 1984 5 := fromScan routeOK 1984 5 (by decide +kernel)
private theorem checked2016 : span (fun i => routeOK i = true) 2016 5 := fromScan routeOK 2016 5 (by decide +kernel)
private theorem checked2048 : span (fun i => routeOK i = true) 2048 5 := fromScan routeOK 2048 5 (by decide +kernel)
private theorem checked2080 : span (fun i => routeOK i = true) 2080 5 := fromScan routeOK 2080 5 (by decide +kernel)
private theorem checked2112 : span (fun i => routeOK i = true) 2112 5 := fromScan routeOK 2112 5 (by decide +kernel)
private theorem checked2144 : span (fun i => routeOK i = true) 2144 5 := fromScan routeOK 2144 5 (by decide +kernel)
private theorem checked2176 : span (fun i => routeOK i = true) 2176 5 := fromScan routeOK 2176 5 (by decide +kernel)
private theorem checked2208 : span (fun i => routeOK i = true) 2208 5 := fromScan routeOK 2208 5 (by decide +kernel)
private theorem checked2240 : span (fun i => routeOK i = true) 2240 5 := fromScan routeOK 2240 5 (by decide +kernel)
private theorem checked2272 : span (fun i => routeOK i = true) 2272 5 := fromScan routeOK 2272 5 (by decide +kernel)
private theorem checked2304 : span (fun i => routeOK i = true) 2304 5 := fromScan routeOK 2304 5 (by decide +kernel)
private theorem checked2336 : span (fun i => routeOK i = true) 2336 5 := fromScan routeOK 2336 5 (by decide +kernel)
private theorem checked2368 : span (fun i => routeOK i = true) 2368 5 := fromScan routeOK 2368 5 (by decide +kernel)
private theorem checked2400 : span (fun i => routeOK i = true) 2400 5 := fromScan routeOK 2400 5 (by decide +kernel)
private theorem checked2432 : span (fun i => routeOK i = true) 2432 5 := fromScan routeOK 2432 5 (by decide +kernel)
private theorem checked2464 : span (fun i => routeOK i = true) 2464 5 := fromScan routeOK 2464 5 (by decide +kernel)
private theorem checked2496 : span (fun i => routeOK i = true) 2496 5 := fromScan routeOK 2496 5 (by decide +kernel)
private theorem checked2528 : span (fun i => routeOK i = true) 2528 5 := fromScan routeOK 2528 5 (by decide +kernel)
private theorem checked2560 : span (fun i => routeOK i = true) 2560 5 := fromScan routeOK 2560 5 (by decide +kernel)
private theorem checked2592 : span (fun i => routeOK i = true) 2592 5 := fromScan routeOK 2592 5 (by decide +kernel)
private theorem checked2624 : span (fun i => routeOK i = true) 2624 5 := fromScan routeOK 2624 5 (by decide +kernel)
private theorem checked2656 : span (fun i => routeOK i = true) 2656 5 := fromScan routeOK 2656 5 (by decide +kernel)
private theorem checked2688 : span (fun i => routeOK i = true) 2688 5 := fromScan routeOK 2688 5 (by decide +kernel)
private theorem checked2720 : span (fun i => routeOK i = true) 2720 5 := fromScan routeOK 2720 5 (by decide +kernel)
private theorem checked2752 : span (fun i => routeOK i = true) 2752 5 := fromScan routeOK 2752 5 (by decide +kernel)
private theorem checked2784 : span (fun i => routeOK i = true) 2784 5 := fromScan routeOK 2784 5 (by decide +kernel)
private theorem checked2816 : span (fun i => routeOK i = true) 2816 5 := fromScan routeOK 2816 5 (by decide +kernel)
private theorem checked2848 : span (fun i => routeOK i = true) 2848 5 := fromScan routeOK 2848 5 (by decide +kernel)
private theorem checked2880 : span (fun i => routeOK i = true) 2880 5 := fromScan routeOK 2880 5 (by decide +kernel)
private theorem checked2912 : span (fun i => routeOK i = true) 2912 5 := fromScan routeOK 2912 5 (by decide +kernel)
private theorem checked2944 : span (fun i => routeOK i = true) 2944 5 := fromScan routeOK 2944 5 (by decide +kernel)
private theorem checked2976 : span (fun i => routeOK i = true) 2976 5 := fromScan routeOK 2976 5 (by decide +kernel)
private theorem checked3008 : span (fun i => routeOK i = true) 3008 5 := fromScan routeOK 3008 5 (by decide +kernel)
private theorem checked3040 : span (fun i => routeOK i = true) 3040 5 := fromScan routeOK 3040 5 (by decide +kernel)
private theorem checked3072 : span (fun i => routeOK i = true) 3072 5 := fromScan routeOK 3072 5 (by decide +kernel)
private theorem checked3104 : span (fun i => routeOK i = true) 3104 5 := fromScan routeOK 3104 5 (by decide +kernel)
private theorem checked3136 : span (fun i => routeOK i = true) 3136 5 := fromScan routeOK 3136 5 (by decide +kernel)
private theorem checked3168 : span (fun i => routeOK i = true) 3168 5 := fromScan routeOK 3168 5 (by decide +kernel)
private theorem checked3200 : span (fun i => routeOK i = true) 3200 5 := fromScan routeOK 3200 5 (by decide +kernel)
private theorem checked3232 : span (fun i => routeOK i = true) 3232 5 := fromScan routeOK 3232 5 (by decide +kernel)
private theorem checked3264 : span (fun i => routeOK i = true) 3264 5 := fromScan routeOK 3264 5 (by decide +kernel)
private theorem checked3296 : span (fun i => routeOK i = true) 3296 5 := fromScan routeOK 3296 5 (by decide +kernel)
private theorem checked3328 : span (fun i => routeOK i = true) 3328 5 := fromScan routeOK 3328 5 (by decide +kernel)
private theorem checked3360 : span (fun i => routeOK i = true) 3360 5 := fromScan routeOK 3360 5 (by decide +kernel)
private theorem checked3392 : span (fun i => routeOK i = true) 3392 5 := fromScan routeOK 3392 5 (by decide +kernel)
private theorem checked3424 : span (fun i => routeOK i = true) 3424 5 := fromScan routeOK 3424 5 (by decide +kernel)
private theorem checked3456 : span (fun i => routeOK i = true) 3456 5 := fromScan routeOK 3456 5 (by decide +kernel)
private theorem checked3488 : span (fun i => routeOK i = true) 3488 5 := fromScan routeOK 3488 5 (by decide +kernel)
private theorem checked3520 : span (fun i => routeOK i = true) 3520 5 := fromScan routeOK 3520 5 (by decide +kernel)
private theorem checked3552 : span (fun i => routeOK i = true) 3552 5 := fromScan routeOK 3552 5 (by decide +kernel)
private theorem checked3584 : span (fun i => routeOK i = true) 3584 5 := fromScan routeOK 3584 5 (by decide +kernel)
private theorem checked3616 : span (fun i => routeOK i = true) 3616 5 := fromScan routeOK 3616 5 (by decide +kernel)
private theorem checked3648 : span (fun i => routeOK i = true) 3648 5 := fromScan routeOK 3648 5 (by decide +kernel)
private theorem checked3680 : span (fun i => routeOK i = true) 3680 5 := fromScan routeOK 3680 5 (by decide +kernel)
private theorem checked3712 : span (fun i => routeOK i = true) 3712 5 := fromScan routeOK 3712 5 (by decide +kernel)
private theorem checked3744 : span (fun i => routeOK i = true) 3744 5 := fromScan routeOK 3744 5 (by decide +kernel)
private theorem checked3776 : span (fun i => routeOK i = true) 3776 5 := fromScan routeOK 3776 5 (by decide +kernel)
private theorem checked3808 : span (fun i => routeOK i = true) 3808 5 := fromScan routeOK 3808 5 (by decide +kernel)
private theorem checked3840 : span (fun i => routeOK i = true) 3840 5 := fromScan routeOK 3840 5 (by decide +kernel)
private theorem checked3872 : span (fun i => routeOK i = true) 3872 5 := fromScan routeOK 3872 5 (by decide +kernel)
private theorem checked3904 : span (fun i => routeOK i = true) 3904 5 := fromScan routeOK 3904 5 (by decide +kernel)
private theorem checked3936 : span (fun i => routeOK i = true) 3936 5 := fromScan routeOK 3936 5 (by decide +kernel)
private theorem checked3968 : span (fun i => routeOK i = true) 3968 5 := fromScan routeOK 3968 5 (by decide +kernel)
private theorem checked4000 : span (fun i => routeOK i = true) 4000 5 := fromScan routeOK 4000 5 (by decide +kernel)
private theorem checked4032 : span (fun i => routeOK i = true) 4032 5 := fromScan routeOK 4032 5 (by decide +kernel)
private theorem checked4064 : span (fun i => routeOK i = true) 4064 5 := fromScan routeOK 4064 5 (by decide +kernel)
private theorem checked4096 : span (fun i => routeOK i = true) 4096 5 := fromScan routeOK 4096 5 (by decide +kernel)
private theorem checked4128 : span (fun i => routeOK i = true) 4128 5 := fromScan routeOK 4128 5 (by decide +kernel)
private theorem checked4160 : span (fun i => routeOK i = true) 4160 5 := fromScan routeOK 4160 5 (by decide +kernel)
private theorem checked4192 : span (fun i => routeOK i = true) 4192 5 := fromScan routeOK 4192 5 (by decide +kernel)
private theorem checked4224 : span (fun i => routeOK i = true) 4224 5 := fromScan routeOK 4224 5 (by decide +kernel)
private theorem checked4256 : span (fun i => routeOK i = true) 4256 5 := fromScan routeOK 4256 5 (by decide +kernel)
private theorem checked4288 : span (fun i => routeOK i = true) 4288 5 := fromScan routeOK 4288 5 (by decide +kernel)
private theorem checked4320 : span (fun i => routeOK i = true) 4320 5 := fromScan routeOK 4320 5 (by decide +kernel)
private theorem checked4352 : span (fun i => routeOK i = true) 4352 5 := fromScan routeOK 4352 5 (by decide +kernel)
private theorem checked4384 : span (fun i => routeOK i = true) 4384 5 := fromScan routeOK 4384 5 (by decide +kernel)
private theorem checked4416 : span (fun i => routeOK i = true) 4416 5 := fromScan routeOK 4416 5 (by decide +kernel)
private theorem checked4448 : span (fun i => routeOK i = true) 4448 5 := fromScan routeOK 4448 5 (by decide +kernel)
private theorem checked4480 : span (fun i => routeOK i = true) 4480 5 := fromScan routeOK 4480 5 (by decide +kernel)
private theorem checked4512 : span (fun i => routeOK i = true) 4512 5 := fromScan routeOK 4512 5 (by decide +kernel)
private theorem checked4544 : span (fun i => routeOK i = true) 4544 5 := fromScan routeOK 4544 5 (by decide +kernel)
private theorem checked4576 : span (fun i => routeOK i = true) 4576 5 := fromScan routeOK 4576 5 (by decide +kernel)
private theorem checked4608 : span (fun i => routeOK i = true) 4608 5 := fromScan routeOK 4608 5 (by decide +kernel)
private theorem checked4640 : span (fun i => routeOK i = true) 4640 5 := fromScan routeOK 4640 5 (by decide +kernel)
private theorem checked4672 : span (fun i => routeOK i = true) 4672 5 := fromScan routeOK 4672 5 (by decide +kernel)
private theorem checked4704 : span (fun i => routeOK i = true) 4704 5 := fromScan routeOK 4704 5 (by decide +kernel)
private theorem checked4736 : span (fun i => routeOK i = true) 4736 5 := fromScan routeOK 4736 5 (by decide +kernel)
private theorem checked4768 : span (fun i => routeOK i = true) 4768 5 := fromScan routeOK 4768 5 (by decide +kernel)
private theorem checked4800 : span (fun i => routeOK i = true) 4800 5 := fromScan routeOK 4800 5 (by decide +kernel)
private theorem checked4832 : span (fun i => routeOK i = true) 4832 5 := fromScan routeOK 4832 5 (by decide +kernel)
private theorem checked4864 : span (fun i => routeOK i = true) 4864 5 := fromScan routeOK 4864 5 (by decide +kernel)
private theorem checked4896 : span (fun i => routeOK i = true) 4896 5 := fromScan routeOK 4896 5 (by decide +kernel)
private theorem checked4928 : span (fun i => routeOK i = true) 4928 5 := fromScan routeOK 4928 5 (by decide +kernel)
private theorem checked4960 : span (fun i => routeOK i = true) 4960 5 := fromScan routeOK 4960 5 (by decide +kernel)
private theorem checked4992 : span (fun i => routeOK i = true) 4992 5 := fromScan routeOK 4992 5 (by decide +kernel)
private theorem checked5024 : span (fun i => routeOK i = true) 5024 5 := fromScan routeOK 5024 5 (by decide +kernel)
private theorem checked5056 : span (fun i => routeOK i = true) 5056 5 := fromScan routeOK 5056 5 (by decide +kernel)
private theorem checked5088 : span (fun i => routeOK i = true) 5088 5 := fromScan routeOK 5088 5 (by decide +kernel)
private theorem checked5120 : span (fun i => routeOK i = true) 5120 5 := fromScan routeOK 5120 5 (by decide +kernel)
private theorem checked5152 : span (fun i => routeOK i = true) 5152 5 := fromScan routeOK 5152 5 (by decide +kernel)
private theorem checked5184 : span (fun i => routeOK i = true) 5184 5 := fromScan routeOK 5184 5 (by decide +kernel)
private theorem checked5216 : span (fun i => routeOK i = true) 5216 5 := fromScan routeOK 5216 5 (by decide +kernel)
private theorem checked5248 : span (fun i => routeOK i = true) 5248 5 := fromScan routeOK 5248 5 (by decide +kernel)
private theorem checked5280 : span (fun i => routeOK i = true) 5280 5 := fromScan routeOK 5280 5 (by decide +kernel)
private theorem checked5312 : span (fun i => routeOK i = true) 5312 5 := fromScan routeOK 5312 5 (by decide +kernel)
private theorem checked5344 : span (fun i => routeOK i = true) 5344 5 := fromScan routeOK 5344 5 (by decide +kernel)
private theorem checked5376 : span (fun i => routeOK i = true) 5376 5 := fromScan routeOK 5376 5 (by decide +kernel)
private theorem checked5408 : span (fun i => routeOK i = true) 5408 5 := fromScan routeOK 5408 5 (by decide +kernel)
private theorem checked5440 : span (fun i => routeOK i = true) 5440 5 := fromScan routeOK 5440 5 (by decide +kernel)
private theorem checked5472 : span (fun i => routeOK i = true) 5472 5 := fromScan routeOK 5472 5 (by decide +kernel)
private theorem checked5504 : span (fun i => routeOK i = true) 5504 5 := fromScan routeOK 5504 5 (by decide +kernel)
private theorem checked5536 : span (fun i => routeOK i = true) 5536 5 := fromScan routeOK 5536 5 (by decide +kernel)
private theorem checked5568 : span (fun i => routeOK i = true) 5568 5 := fromScan routeOK 5568 5 (by decide +kernel)
private theorem checked5600 : span (fun i => routeOK i = true) 5600 5 := fromScan routeOK 5600 5 (by decide +kernel)
private theorem checked5632 : span (fun i => routeOK i = true) 5632 5 := fromScan routeOK 5632 5 (by decide +kernel)
private theorem checked5664 : span (fun i => routeOK i = true) 5664 5 := fromScan routeOK 5664 5 (by decide +kernel)
private theorem checked5696 : span (fun i => routeOK i = true) 5696 5 := fromScan routeOK 5696 5 (by decide +kernel)
private theorem checked5728 : span (fun i => routeOK i = true) 5728 5 := fromScan routeOK 5728 5 (by decide +kernel)
private theorem checked5760 : span (fun i => routeOK i = true) 5760 5 := fromScan routeOK 5760 5 (by decide +kernel)
private theorem checked5792 : span (fun i => routeOK i = true) 5792 5 := fromScan routeOK 5792 5 (by decide +kernel)
private theorem checked5824 : span (fun i => routeOK i = true) 5824 5 := fromScan routeOK 5824 5 (by decide +kernel)
private theorem checked5856 : span (fun i => routeOK i = true) 5856 5 := fromScan routeOK 5856 5 (by decide +kernel)
private theorem checked5888 : span (fun i => routeOK i = true) 5888 5 := fromScan routeOK 5888 5 (by decide +kernel)
private theorem checked5920 : span (fun i => routeOK i = true) 5920 5 := fromScan routeOK 5920 5 (by decide +kernel)
private theorem checked5952 : span (fun i => routeOK i = true) 5952 5 := fromScan routeOK 5952 5 (by decide +kernel)
private theorem checked5984 : span (fun i => routeOK i = true) 5984 5 := fromScan routeOK 5984 5 (by decide +kernel)
private theorem checked6016 : span (fun i => routeOK i = true) 6016 5 := fromScan routeOK 6016 5 (by decide +kernel)
private theorem checked6048 : span (fun i => routeOK i = true) 6048 5 := fromScan routeOK 6048 5 (by decide +kernel)
private theorem checked6080 : span (fun i => routeOK i = true) 6080 5 := fromScan routeOK 6080 5 (by decide +kernel)
private theorem checked6112 : span (fun i => routeOK i = true) 6112 5 := fromScan routeOK 6112 5 (by decide +kernel)
private theorem checked6144 : span (fun i => routeOK i = true) 6144 5 := fromScan routeOK 6144 5 (by decide +kernel)
private theorem checked6176 : span (fun i => routeOK i = true) 6176 5 := fromScan routeOK 6176 5 (by decide +kernel)
private theorem checked6208 : span (fun i => routeOK i = true) 6208 5 := fromScan routeOK 6208 5 (by decide +kernel)
private theorem checked6240 : span (fun i => routeOK i = true) 6240 5 := fromScan routeOK 6240 5 (by decide +kernel)
private theorem checked6272 : span (fun i => routeOK i = true) 6272 5 := fromScan routeOK 6272 5 (by decide +kernel)
private theorem checked6304 : span (fun i => routeOK i = true) 6304 5 := fromScan routeOK 6304 5 (by decide +kernel)
private theorem checked6336 : span (fun i => routeOK i = true) 6336 5 := fromScan routeOK 6336 5 (by decide +kernel)
private theorem checked6368 : span (fun i => routeOK i = true) 6368 5 := fromScan routeOK 6368 5 (by decide +kernel)
private theorem checked6400 : span (fun i => routeOK i = true) 6400 5 := fromScan routeOK 6400 5 (by decide +kernel)
private theorem checked6432 : span (fun i => routeOK i = true) 6432 5 := fromScan routeOK 6432 5 (by decide +kernel)
private theorem checked6464 : span (fun i => routeOK i = true) 6464 5 := fromScan routeOK 6464 5 (by decide +kernel)
private theorem checked6496 : span (fun i => routeOK i = true) 6496 5 := fromScan routeOK 6496 5 (by decide +kernel)
private theorem checked6528 : span (fun i => routeOK i = true) 6528 5 := fromScan routeOK 6528 5 (by decide +kernel)
private theorem checked6560 : span (fun i => routeOK i = true) 6560 5 := fromScan routeOK 6560 5 (by decide +kernel)
private theorem checked6592 : span (fun i => routeOK i = true) 6592 5 := fromScan routeOK 6592 5 (by decide +kernel)
private theorem checked6624 : span (fun i => routeOK i = true) 6624 5 := fromScan routeOK 6624 5 (by decide +kernel)
private theorem checked6656 : span (fun i => routeOK i = true) 6656 5 := fromScan routeOK 6656 5 (by decide +kernel)
private theorem checked6688 : span (fun i => routeOK i = true) 6688 5 := fromScan routeOK 6688 5 (by decide +kernel)
private theorem checked6720 : span (fun i => routeOK i = true) 6720 5 := fromScan routeOK 6720 5 (by decide +kernel)
private theorem checked6752 : span (fun i => routeOK i = true) 6752 5 := fromScan routeOK 6752 5 (by decide +kernel)
private theorem checked6784 : span (fun i => routeOK i = true) 6784 5 := fromScan routeOK 6784 5 (by decide +kernel)
private theorem checked6816 : span (fun i => routeOK i = true) 6816 5 := fromScan routeOK 6816 5 (by decide +kernel)
private theorem checked6848 : span (fun i => routeOK i = true) 6848 5 := fromScan routeOK 6848 5 (by decide +kernel)
private theorem checked6880 : span (fun i => routeOK i = true) 6880 5 := fromScan routeOK 6880 5 (by decide +kernel)
private theorem checked6912 : span (fun i => routeOK i = true) 6912 5 := fromScan routeOK 6912 5 (by decide +kernel)
private theorem checked6944 : span (fun i => routeOK i = true) 6944 5 := fromScan routeOK 6944 5 (by decide +kernel)
private theorem checked6976 : span (fun i => routeOK i = true) 6976 5 := fromScan routeOK 6976 5 (by decide +kernel)
private theorem checked7008 : span (fun i => routeOK i = true) 7008 5 := fromScan routeOK 7008 5 (by decide +kernel)
private theorem checked7040 : span (fun i => routeOK i = true) 7040 5 := fromScan routeOK 7040 5 (by decide +kernel)
private theorem checked7072 : span (fun i => routeOK i = true) 7072 5 := fromScan routeOK 7072 5 (by decide +kernel)
private theorem checked7104 : span (fun i => routeOK i = true) 7104 5 := fromScan routeOK 7104 5 (by decide +kernel)
private theorem checked7136 : span (fun i => routeOK i = true) 7136 5 := fromScan routeOK 7136 5 (by decide +kernel)
private theorem checked7168 : span (fun i => routeOK i = true) 7168 5 := fromScan routeOK 7168 5 (by decide +kernel)
private theorem checked7200 : span (fun i => routeOK i = true) 7200 5 := fromScan routeOK 7200 5 (by decide +kernel)
private theorem checked7232 : span (fun i => routeOK i = true) 7232 5 := fromScan routeOK 7232 5 (by decide +kernel)
private theorem checked7264 : span (fun i => routeOK i = true) 7264 5 := fromScan routeOK 7264 5 (by decide +kernel)
private theorem checked7296 : span (fun i => routeOK i = true) 7296 5 := fromScan routeOK 7296 5 (by decide +kernel)
private theorem checked7328 : span (fun i => routeOK i = true) 7328 5 := fromScan routeOK 7328 5 (by decide +kernel)
private theorem checked7360 : span (fun i => routeOK i = true) 7360 5 := fromScan routeOK 7360 5 (by decide +kernel)
private theorem checked7392 : span (fun i => routeOK i = true) 7392 5 := fromScan routeOK 7392 5 (by decide +kernel)
private theorem checked7424 : span (fun i => routeOK i = true) 7424 5 := fromScan routeOK 7424 5 (by decide +kernel)
private theorem checked7456 : span (fun i => routeOK i = true) 7456 5 := fromScan routeOK 7456 5 (by decide +kernel)
private theorem checked7488 : span (fun i => routeOK i = true) 7488 5 := fromScan routeOK 7488 5 (by decide +kernel)
private theorem checked7520 : span (fun i => routeOK i = true) 7520 5 := fromScan routeOK 7520 5 (by decide +kernel)
private theorem checked7552 : span (fun i => routeOK i = true) 7552 5 := fromScan routeOK 7552 5 (by decide +kernel)
private theorem checked7584 : span (fun i => routeOK i = true) 7584 5 := fromScan routeOK 7584 5 (by decide +kernel)
private theorem checked7616 : span (fun i => routeOK i = true) 7616 5 := fromScan routeOK 7616 5 (by decide +kernel)
private theorem checked7648 : span (fun i => routeOK i = true) 7648 5 := fromScan routeOK 7648 5 (by decide +kernel)
private theorem checked7680 : span (fun i => routeOK i = true) 7680 5 := fromScan routeOK 7680 5 (by decide +kernel)
private theorem checked7712 : span (fun i => routeOK i = true) 7712 5 := fromScan routeOK 7712 5 (by decide +kernel)
private theorem checked7744 : span (fun i => routeOK i = true) 7744 5 := fromScan routeOK 7744 5 (by decide +kernel)
private theorem checked7776 : span (fun i => routeOK i = true) 7776 5 := fromScan routeOK 7776 5 (by decide +kernel)
private theorem checked7808 : span (fun i => routeOK i = true) 7808 5 := fromScan routeOK 7808 5 (by decide +kernel)
private theorem checked7840 : span (fun i => routeOK i = true) 7840 5 := fromScan routeOK 7840 5 (by decide +kernel)
private theorem checked7872 : span (fun i => routeOK i = true) 7872 5 := fromScan routeOK 7872 5 (by decide +kernel)
private theorem checked7904 : span (fun i => routeOK i = true) 7904 5 := fromScan routeOK 7904 5 (by decide +kernel)
private theorem checked7936 : span (fun i => routeOK i = true) 7936 5 := fromScan routeOK 7936 5 (by decide +kernel)
private theorem checked7968 : span (fun i => routeOK i = true) 7968 5 := fromScan routeOK 7968 5 (by decide +kernel)
private theorem checked8000 : span (fun i => routeOK i = true) 8000 5 := fromScan routeOK 8000 5 (by decide +kernel)
private theorem checked8032 : span (fun i => routeOK i = true) 8032 5 := fromScan routeOK 8032 5 (by decide +kernel)
private theorem checked8064 : span (fun i => routeOK i = true) 8064 5 := fromScan routeOK 8064 5 (by decide +kernel)
private theorem checked8096 : span (fun i => routeOK i = true) 8096 5 := fromScan routeOK 8096 5 (by decide +kernel)
private theorem checked8128 : span (fun i => routeOK i = true) 8128 5 := fromScan routeOK 8128 5 (by decide +kernel)
private theorem checked8160 : span (fun i => routeOK i = true) 8160 5 := fromScan routeOK 8160 5 (by decide +kernel)
private theorem checked8192 : span (fun i => routeOK i = true) 8192 5 := fromScan routeOK 8192 5 (by decide +kernel)
private theorem checked8224 : span (fun i => routeOK i = true) 8224 5 := fromScan routeOK 8224 5 (by decide +kernel)
private theorem checked8256 : span (fun i => routeOK i = true) 8256 5 := fromScan routeOK 8256 5 (by decide +kernel)
private theorem checked8288 : span (fun i => routeOK i = true) 8288 5 := fromScan routeOK 8288 5 (by decide +kernel)
private theorem checked8320 : span (fun i => routeOK i = true) 8320 5 := fromScan routeOK 8320 5 (by decide +kernel)
private theorem checked8352 : span (fun i => routeOK i = true) 8352 5 := fromScan routeOK 8352 5 (by decide +kernel)
private theorem checked8384 : span (fun i => routeOK i = true) 8384 5 := fromScan routeOK 8384 5 (by decide +kernel)
private theorem checked8416 : span (fun i => routeOK i = true) 8416 5 := fromScan routeOK 8416 5 (by decide +kernel)
private theorem checked8448 : span (fun i => routeOK i = true) 8448 5 := fromScan routeOK 8448 5 (by decide +kernel)
private theorem checked8480 : span (fun i => routeOK i = true) 8480 5 := fromScan routeOK 8480 5 (by decide +kernel)
private theorem checked8512 : span (fun i => routeOK i = true) 8512 5 := fromScan routeOK 8512 5 (by decide +kernel)
private theorem checked8544 : span (fun i => routeOK i = true) 8544 5 := fromScan routeOK 8544 5 (by decide +kernel)
private theorem checked8576 : span (fun i => routeOK i = true) 8576 5 := fromScan routeOK 8576 5 (by decide +kernel)
private theorem checked8608 : span (fun i => routeOK i = true) 8608 5 := fromScan routeOK 8608 5 (by decide +kernel)
private theorem checked8640 : span (fun i => routeOK i = true) 8640 5 := fromScan routeOK 8640 5 (by decide +kernel)
private theorem checked8672 : span (fun i => routeOK i = true) 8672 5 := fromScan routeOK 8672 5 (by decide +kernel)
private theorem checked8704 : span (fun i => routeOK i = true) 8704 5 := fromScan routeOK 8704 5 (by decide +kernel)
private theorem checked8736 : span (fun i => routeOK i = true) 8736 5 := fromScan routeOK 8736 5 (by decide +kernel)
private theorem checked8768 : span (fun i => routeOK i = true) 8768 5 := fromScan routeOK 8768 5 (by decide +kernel)
private theorem checked8800 : span (fun i => routeOK i = true) 8800 5 := fromScan routeOK 8800 5 (by decide +kernel)
private theorem checked8832 : span (fun i => routeOK i = true) 8832 5 := fromScan routeOK 8832 5 (by decide +kernel)
private theorem checked8864 : span (fun i => routeOK i = true) 8864 5 := fromScan routeOK 8864 5 (by decide +kernel)
private theorem checked8896 : span (fun i => routeOK i = true) 8896 5 := fromScan routeOK 8896 5 (by decide +kernel)
private theorem checked8928 : span (fun i => routeOK i = true) 8928 5 := fromScan routeOK 8928 5 (by decide +kernel)
private theorem checked8960 : span (fun i => routeOK i = true) 8960 5 := fromScan routeOK 8960 5 (by decide +kernel)
private theorem checked8992 : span (fun i => routeOK i = true) 8992 5 := fromScan routeOK 8992 5 (by decide +kernel)
private theorem checked9024 : span (fun i => routeOK i = true) 9024 5 := fromScan routeOK 9024 5 (by decide +kernel)
private theorem checked9056 : span (fun i => routeOK i = true) 9056 5 := fromScan routeOK 9056 5 (by decide +kernel)
private theorem checked9088 : span (fun i => routeOK i = true) 9088 5 := fromScan routeOK 9088 5 (by decide +kernel)
private theorem checked9120 : span (fun i => routeOK i = true) 9120 5 := fromScan routeOK 9120 5 (by decide +kernel)
private theorem checked9152 : span (fun i => routeOK i = true) 9152 5 := fromScan routeOK 9152 5 (by decide +kernel)
private theorem checked9184 : span (fun i => routeOK i = true) 9184 5 := fromScan routeOK 9184 5 (by decide +kernel)
private theorem checked9216 : span (fun i => routeOK i = true) 9216 5 := fromScan routeOK 9216 5 (by decide +kernel)
private theorem checked9248 : span (fun i => routeOK i = true) 9248 5 := fromScan routeOK 9248 5 (by decide +kernel)
private theorem checked9280 : span (fun i => routeOK i = true) 9280 5 := fromScan routeOK 9280 5 (by decide +kernel)
private theorem checked9312 : span (fun i => routeOK i = true) 9312 5 := fromScan routeOK 9312 5 (by decide +kernel)
private theorem checked9344 : span (fun i => routeOK i = true) 9344 5 := fromScan routeOK 9344 5 (by decide +kernel)
private theorem checked9376 : span (fun i => routeOK i = true) 9376 5 := fromScan routeOK 9376 5 (by decide +kernel)
private theorem checked : span (fun i => routeOK i = true) 0 14 := ⟨⟨⟨⟨⟨⟨⟨⟨⟨checked0,checked32⟩,⟨checked64,checked96⟩⟩,⟨⟨checked128,checked160⟩,⟨checked192,checked224⟩⟩⟩,⟨⟨⟨checked256,checked288⟩,⟨checked320,checked352⟩⟩,⟨⟨checked384,checked416⟩,⟨checked448,checked480⟩⟩⟩⟩,⟨⟨⟨⟨checked512,checked544⟩,⟨checked576,checked608⟩⟩,⟨⟨checked640,checked672⟩,⟨checked704,checked736⟩⟩⟩,⟨⟨⟨checked768,checked800⟩,⟨checked832,checked864⟩⟩,⟨⟨checked896,checked928⟩,⟨checked960,checked992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked1024,checked1056⟩,⟨checked1088,checked1120⟩⟩,⟨⟨checked1152,checked1184⟩,⟨checked1216,checked1248⟩⟩⟩,⟨⟨⟨checked1280,checked1312⟩,⟨checked1344,checked1376⟩⟩,⟨⟨checked1408,checked1440⟩,⟨checked1472,checked1504⟩⟩⟩⟩,⟨⟨⟨⟨checked1536,checked1568⟩,⟨checked1600,checked1632⟩⟩,⟨⟨checked1664,checked1696⟩,⟨checked1728,checked1760⟩⟩⟩,⟨⟨⟨checked1792,checked1824⟩,⟨checked1856,checked1888⟩⟩,⟨⟨checked1920,checked1952⟩,⟨checked1984,checked2016⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨checked2048,checked2080⟩,⟨checked2112,checked2144⟩⟩,⟨⟨checked2176,checked2208⟩,⟨checked2240,checked2272⟩⟩⟩,⟨⟨⟨checked2304,checked2336⟩,⟨checked2368,checked2400⟩⟩,⟨⟨checked2432,checked2464⟩,⟨checked2496,checked2528⟩⟩⟩⟩,⟨⟨⟨⟨checked2560,checked2592⟩,⟨checked2624,checked2656⟩⟩,⟨⟨checked2688,checked2720⟩,⟨checked2752,checked2784⟩⟩⟩,⟨⟨⟨checked2816,checked2848⟩,⟨checked2880,checked2912⟩⟩,⟨⟨checked2944,checked2976⟩,⟨checked3008,checked3040⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked3072,checked3104⟩,⟨checked3136,checked3168⟩⟩,⟨⟨checked3200,checked3232⟩,⟨checked3264,checked3296⟩⟩⟩,⟨⟨⟨checked3328,checked3360⟩,⟨checked3392,checked3424⟩⟩,⟨⟨checked3456,checked3488⟩,⟨checked3520,checked3552⟩⟩⟩⟩,⟨⟨⟨⟨checked3584,checked3616⟩,⟨checked3648,checked3680⟩⟩,⟨⟨checked3712,checked3744⟩,⟨checked3776,checked3808⟩⟩⟩,⟨⟨⟨checked3840,checked3872⟩,⟨checked3904,checked3936⟩⟩,⟨⟨checked3968,checked4000⟩,⟨checked4032,checked4064⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨checked4096,checked4128⟩,⟨checked4160,checked4192⟩⟩,⟨⟨checked4224,checked4256⟩,⟨checked4288,checked4320⟩⟩⟩,⟨⟨⟨checked4352,checked4384⟩,⟨checked4416,checked4448⟩⟩,⟨⟨checked4480,checked4512⟩,⟨checked4544,checked4576⟩⟩⟩⟩,⟨⟨⟨⟨checked4608,checked4640⟩,⟨checked4672,checked4704⟩⟩,⟨⟨checked4736,checked4768⟩,⟨checked4800,checked4832⟩⟩⟩,⟨⟨⟨checked4864,checked4896⟩,⟨checked4928,checked4960⟩⟩,⟨⟨checked4992,checked5024⟩,⟨checked5056,checked5088⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked5120,checked5152⟩,⟨checked5184,checked5216⟩⟩,⟨⟨checked5248,checked5280⟩,⟨checked5312,checked5344⟩⟩⟩,⟨⟨⟨checked5376,checked5408⟩,⟨checked5440,checked5472⟩⟩,⟨⟨checked5504,checked5536⟩,⟨checked5568,checked5600⟩⟩⟩⟩,⟨⟨⟨⟨checked5632,checked5664⟩,⟨checked5696,checked5728⟩⟩,⟨⟨checked5760,checked5792⟩,⟨checked5824,checked5856⟩⟩⟩,⟨⟨⟨checked5888,checked5920⟩,⟨checked5952,checked5984⟩⟩,⟨⟨checked6016,checked6048⟩,⟨checked6080,checked6112⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨checked6144,checked6176⟩,⟨checked6208,checked6240⟩⟩,⟨⟨checked6272,checked6304⟩,⟨checked6336,checked6368⟩⟩⟩,⟨⟨⟨checked6400,checked6432⟩,⟨checked6464,checked6496⟩⟩,⟨⟨checked6528,checked6560⟩,⟨checked6592,checked6624⟩⟩⟩⟩,⟨⟨⟨⟨checked6656,checked6688⟩,⟨checked6720,checked6752⟩⟩,⟨⟨checked6784,checked6816⟩,⟨checked6848,checked6880⟩⟩⟩,⟨⟨⟨checked6912,checked6944⟩,⟨checked6976,checked7008⟩⟩,⟨⟨checked7040,checked7072⟩,⟨checked7104,checked7136⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked7168,checked7200⟩,⟨checked7232,checked7264⟩⟩,⟨⟨checked7296,checked7328⟩,⟨checked7360,checked7392⟩⟩⟩,⟨⟨⟨checked7424,checked7456⟩,⟨checked7488,checked7520⟩⟩,⟨⟨checked7552,checked7584⟩,⟨checked7616,checked7648⟩⟩⟩⟩,⟨⟨⟨⟨checked7680,checked7712⟩,⟨checked7744,checked7776⟩⟩,⟨⟨checked7808,checked7840⟩,⟨checked7872,checked7904⟩⟩⟩,⟨⟨⟨checked7936,checked7968⟩,⟨checked8000,checked8032⟩⟩,⟨⟨checked8064,checked8096⟩,⟨checked8128,checked8160⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨checked8192,checked8224⟩,⟨checked8256,checked8288⟩⟩,⟨⟨checked8320,checked8352⟩,⟨checked8384,checked8416⟩⟩⟩,⟨⟨⟨checked8448,checked8480⟩,⟨checked8512,checked8544⟩⟩,⟨⟨checked8576,checked8608⟩,⟨checked8640,checked8672⟩⟩⟩⟩,⟨⟨⟨⟨checked8704,checked8736⟩,⟨checked8768,checked8800⟩⟩,⟨⟨checked8832,checked8864⟩,⟨checked8896,checked8928⟩⟩⟩,⟨⟨⟨checked8960,checked8992⟩,⟨checked9024,checked9056⟩⟩,⟨⟨checked9088,checked9120⟩,⟨checked9152,checked9184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨checked9216,checked9248⟩,⟨checked9280,checked9312⟩⟩,⟨⟨checked9344,checked9376⟩,(pad 9408 6 (by decide))⟩⟩,(pad 9472 8 (by decide))⟩,(pad 9728 9 (by decide))⟩⟩,(pad 10240 11 (by decide))⟩,(pad 12288 12 (by decide))⟩⟩
private theorem first (g : Cell → Pair) (hg : valid g) (ne : g ≠ grid)
    (agree : ∀ p ∈ given, g p = grid p) : ∀ i < 9377, sudoku16_xor_85_witness_clause_model (atom g) i := by
  intro i hi
  have flag := of_span _ 14 0 i checked (Nat.zero_le _) (by omega)
  have eq : (initial i).mask = get i := by simpa [routeOK,hi] using flag
  change Holds (atom g) (get i)
  rw [← eq]
  exact (initial i).holds g hg ne agree
theorem _root_.solution :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    let given := ([(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,0,2,2),(0,0,3,3),(0,1,0,2),(0,1,1,3),(0,1,2,1),(0,1,2,3),(0,1,3,0),(0,2,0,1),(0,2,0,3),(0,2,1,0),(0,2,1,2),(0,2,2,0),(0,2,3,0),(0,3,0,0),(0,3,1,2),(0,3,2,0),(0,3,2,3),(0,3,3,1),(0,3,3,2),(1,0,0,2),(1,0,1,2),(1,0,2,0),(1,0,2,2),(1,0,3,1),(1,0,3,3),(1,1,0,0),(1,1,0,3),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,3,2),(1,2,0,1),(1,2,1,0),(1,2,2,3),(1,2,3,2),(1,2,3,3),(1,3,0,2),(1,3,1,1),(1,3,1,3),(1,3,2,1),(1,3,3,0),(2,0,0,0),(2,0,1,0),(2,0,1,2),(2,0,1,3),(2,0,2,1),(2,0,3,0),(2,1,0,1),(2,1,1,0),(2,1,2,2),(2,1,3,2),(2,1,3,3),(2,2,0,0),(2,2,1,1),(2,2,2,2),(2,2,2,3),(2,2,3,1),(2,3,0,2),(2,3,0,3),(2,3,1,3),(2,3,2,0),(2,3,3,1),(3,0,0,3),(3,0,1,0),(3,0,1,1),(3,0,2,3),(3,0,3,2),(3,1,0,3),(3,1,1,2),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,2,0,2),(3,2,1,3),(3,2,2,0),(3,2,2,1),(3,2,3,2),(3,3,0,0),(3,3,0,1),(3,3,1,0),(3,3,2,2),(3,3,3,3)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).toFinset
    ∀ other, valid other → other ≠ grid → ∃ p ∈ given, other p ≠ grid p := by
  change ∀ g, valid g → g ≠ grid → ∃ p ∈ given, g p ≠ grid p
  intro g hg ne
  by_contra! agree
  have step0 := first g hg ne agree
  have step1 := sudoku16_xor_85_witness_rup_9377_13631 (atom g) step0
  have step2 := sudoku16_xor_85_witness_rup_13632_14541 (atom g) step1
  have step3 := sudoku16_xor_85_witness_rup_14542_15332 (atom g) step2
  have step4 := sudoku16_xor_85_witness_rup_15333_16151 (atom g) step3
  have step5 := sudoku16_xor_85_witness_rup_16152_17717 (atom g) step4
  have step6 := sudoku16_xor_85_witness_rup_17718_18657 (atom g) step5
  have step7 := sudoku16_xor_85_witness_rup_18658_19358 (atom g) step6
  have step8 := sudoku16_xor_85_witness_rup_19359_20048 (atom g) step7
  have step9 := sudoku16_xor_85_witness_rup_20049_21068 (atom g) step8
  have step10 := sudoku16_xor_85_witness_rup_21069_21891 (atom g) step9
  have step11 := sudoku16_xor_85_witness_rup_21892_22668 (atom g) step10
  have step12 := sudoku16_xor_85_witness_rup_22669_23461 (atom g) step11
  have step13 := sudoku16_xor_85_witness_rup_23462_24362 (atom g) step12
  obtain ⟨i,_,flag,_⟩ := step13 24362 (by decide)
  have empty : get 24362 = 0 := by decide +kernel
  simp [empty] at flag
end Xor85Sudoku
#print axioms solution
