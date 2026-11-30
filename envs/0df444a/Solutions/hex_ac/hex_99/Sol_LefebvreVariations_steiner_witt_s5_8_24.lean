-- Prove2me | solution 1 for LefebvreVariations.steiner_witt_s5_8_24
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:08:33.84526+00:00
-- url     : https://prove2.me/submissions/4059ba59-1a4b-49cf-a330-2bf8c4e5c175

import Definitions.hex_f6.hex_d5.Def_SteinerSystem
import Mathlib

open Finset

namespace Witt

/-- Column `i`: bit `j` is set iff point `i` lies in octad `j` (from `golay_octads.py`). -/
def wittCols : List ℕ := [
  0x510c1090881a1088e2a04440a58450834214d0418c62490a88112d285b10a9460850500c96094a042491688914189458a62229483544c08616149150446911509509554b22240e286824c894949682a0a90ce864a93902a54a34a4a98ae8d,
  0x4021440a4543048288c41428d04242861a12504144d202099514193509a25258130540c2310a25252020935104144989522a944994c61444429098288512630950951c63280b20544c8c3249a2525915289514a8cc4264b092c9382c652a6b,
  0x4a02864049202494859088901489146860188232aa0908c632821b411454c66050824854c04642a122420ce0c0952461310d2706524096240cb05608a0988886c192592c8a492124850d45246546412c4a688c82d8aa3886324c4cc54d653,
  0x2042488124c410a154250034889188a504885130c92140305b20514a29428d98422a1081aa18191810d018b0424895a1941115885b249091492884505431a0b09069225336042c2a5068286a419598914b6108b432449c4993272433a4c993,
  0x21003442190c09512824424910a07099054048c0b521204864d0a14a1682b2648414889252241894092860b20230aa416c112a4864da0882b1148490680e50c89016a26cc8445415b090285581aa646134990b48324562486cd8c4325b2993,
  0x909088c12025046260ca00c85082a5131110224d2188520cc514c60930c470e0290126284848c444c8109c512892304198b08e318702485304a32849048c1a2614648c786181308c912632308e30c44c189c63187290c6238647186c3871e,
  0x12008c48a040ca2c20e0886020d23220e0a220818e0ca2460e044780e0e0e03c491028606311c24111088c1c86231c08c1c441c1f01e03090c441c47111c0c41c083c1f01c308c41c31c1a1c1c07c2841c0c1c1f01c7070701ee03e03e03f8,
  0x105121101510521091a850860440a4e848908a18074414535086922c82490b6a006449182880e811a1452908e08071420a9c256c82a852189081341a1a41492a0aa092aab142811a8142b08eb14894560550b106555c5015a4a0b54a97514d,
  0x89206008c05447a05104c10a22400722c0b034aa0143919026504184c1367305440c22100694c0683918224552a00d320488922d7912050240dd102416b021ba64589086416e0892a098100eb24cdc0a20225d286d00b64c66a6d990264e6,
  0x860905142210134409e02a031052c009c1c2062118d128209c3388118d8e1c1080c844882ce4100ca04cc60881ae430413a46060e1c02d6026462480ce414013c8c460e1cd04a46042319e424063d0813cc6060e1c8c6c70e12031e31fc38,
  0x400aa01428a84c0092540b06038143144928940804b80a2c9089622b424934942058b1043083161240a2d10921004ea20d641a9342a8aa048882c824258146d20d2092954c830125614548b14e8894a98528b105aaa250145b40aab568b14d,
  0x44c0600700a8385851092114214004dd004c4b5201446e1025a04184c2c98cc8a4122110056b009446e02242ad200ec2048891d286cc06024322e024294c26459ba09086469188915098100d4db3230a202262d79100a9b399592670264e6,
  0x108850a04920a023314a011844a28908a84292860948c812a1422a54629614a8908a014854512a208852251418a4928a34a064928d483121830528a308a2851432232ca5510c0aa482a1529292b0a9221923511954a4a912a5514954a952b5,
  0x40141821921488821a9020d12c03019250c50449406a082505a284e1b41499300ca20e06018930c8a082425825140714a0b1712529914180ca12500ca0931a24a24a710998882171123685071325324352425a52992034a4c98992990d9b26,
  0x6031092801920c4436061204904d4036224019212710d02360cc881272721c11030039485324083140334614865241046c5860631e0850a0598618833242406c30c4631e11035862424e6242439c2086c3460631e0939390e121ce1ce1c38,
  0xa0461222026150863811140162906238106210c6382514438088f0638383e00a120540b062381420514478230463818870638383e01060316238231223828470470783e0121463818c70438383e008c70478383e031c1c1f01c1f01f01fc0,
  0x20858104c24826107c008582180e183c024826107c006187c030f007c03fc00101c1182c183c020c261878024187c020f807c03fc001182c183c00c1c3c0307807807fc0024187c020f807c03fc0030f807803fc003e01fe001fe001ffe000,
  0x112602070070381f8001260260301fc00070381f800381f8003f0007ffc00001260260301fc00070381f800381f8003f0007ffc0000260301fc00301fc003f8007ff80000381f8003f0007ffc00003f0007ffc00003ffe00001ffffe000000,
  0x2238023803803fe000023803803fe00003803fe00003fe00003ffff8000000023803803fe00003803fe00003fe00003ffff800000003803fe00003fe00003ffff800000003fe00003ffff800000003ffff800000003fffffffe00000000000,
  0x43c003c003ffc0000003c003ffc0000003ffc0000003ffffffc0000000000003c003ffc0000003ffc0000003ffffffc0000000000003ffc0000003ffffffc0000000000003ffffffc0000000000003ffffffffffffc0000000000000000000,
  0x7c0003fffc0000000003fffc0000000003fffffffffc00000000000000000003fffc0000000003fffffffffc00000000000000000003fffffffffc00000000000000000003fffffffffffffffffffc00000000000000000000000000000000,
  0x7ffffc00000000000003fffffffffffffc000000000000000000000000000003fffffffffffffc000000000000000000000000000003fffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000,
  0x7ffffffffffffffffffc00000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

/-- `x` is a power of two below `2 ^ 759`. -/
def single (x : ℕ) : Bool := x != 0 && x &&& (x - 1) == 0 && x < 2 ^ 759

/-- `single` holds for `acc` ANDed with every `k`-element sublist of `L`. -/
def go : ℕ → ℕ → List ℕ → Bool
  | 0, acc, _ => single acc
  | _ + 1, _, [] => true
  | k + 1, acc, x :: xs => go k (acc &&& x) xs && go (k + 1) acc xs

def col (i : ℕ) : ℕ := wittCols.getD i 0

/-- Octad `j`. `2 ^ j &&& x ≠ 0` tests bit `j` of `x` without a shift, which the kernel
does not accelerate. -/
def blk (j : ℕ) : Finset (Fin 24) := univ.filter (fun i => 2 ^ j &&& col i.val ≠ 0)

lemma mem_blk (j : ℕ) (i : Fin 24) : i ∈ blk j ↔ (col i.val).testBit j = true := by
  simp only [blk, mem_filter, mem_univ, true_and, Nat.two_pow_and]
  cases (col i.val).testBit j <;> simp

lemma single_spec {x : ℕ} (h : single x = true) :
    ∃ p < 759, ∀ j, x.testBit j = true ↔ j = p := by
  simp only [single, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hx0, hand⟩, hlt⟩ := h
  obtain ⟨p, rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hx0).mp hand
  refine ⟨p, (Nat.pow_lt_pow_iff_right (by decide)).mp hlt, fun j => ?_⟩
  rw [Nat.testBit_two_pow]
  simp [eq_comm]

theorem go_sound : ∀ (L : List ℕ) (k acc : ℕ), go k acc L = true → ∀ l, List.Sublist l L →
    l.length = k → ∃ p < 759, ∀ j, (acc.testBit j = true ∧ ∀ y ∈ l, y.testBit j = true) ↔ j = p
  | L, 0, acc, h, l, _, hl => by
    rw [List.length_eq_zero_iff] at hl
    subst hl
    have h' : single acc = true := by cases L <;> simpa [go] using h
    obtain ⟨p, hp, H⟩ := single_spec h'
    exact ⟨p, hp, fun j => by simp [H]⟩
  | [], k + 1, acc, _, l, hs, hl => by
    rw [List.sublist_nil] at hs
    subst hs
    simp at hl
  | x :: xs, k + 1, acc, h, l, hs, hl => by
    simp only [go, Bool.and_eq_true] at h
    cases hs with
    | cons _ hs' => exact go_sound xs (k + 1) acc h.2 l hs' hl
    | cons_cons _ hs' =>
      obtain ⟨p, hp, H⟩ := go_sound xs k (acc &&& x) h.1 _ hs' (by simpa using hl)
      refine ⟨p, hp, fun j => ?_⟩
      rw [← H j]
      simp only [Nat.testBit_land, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto

end Witt

lemma witt_go : Witt.go 5 (2 ^ 759 - 1) Witt.wittCols = true := by decide +kernel

lemma witt_sized : ∀ j < 759, #(Witt.blk j) = 8 := by decide +kernel

lemma witt_cols : (List.finRange 24).map (fun i => Witt.col i.val) = Witt.wittCols := by
  decide +kernel

theorem solution : Nonempty (SteinerSystem 24 8 5) := by
  refine ⟨{ blocks := (range 759).image Witt.blk, sized := ?_, cover := ?_ }⟩
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact witt_sized j (mem_range.mp hj)
  · intro c hc
    have hsub : List.Sublist (c.sort.map (fun i => Witt.col i.val)) Witt.wittCols := by
      rw [← witt_cols]
      refine List.Sublist.map _ ?_
      exact List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
        ((sort_nodup _ _).subperm (fun x _ => List.mem_finRange x)) (pairwise_sort _ _)
        (List.pairwise_le_finRange 24)
    obtain ⟨p, hp, H⟩ := Witt.go_sound _ 5 _ witt_go _ hsub (by simp [length_sort, hc])
    have key : ∀ j < 759, c ⊆ Witt.blk j ↔ j = p := by
      intro j hj
      rw [← H j, Nat.testBit_two_pow_sub_one]
      simp only [decide_eq_true_eq, hj, true_and, List.mem_map, mem_sort]
      constructor
      · rintro hcj y ⟨i, hi, rfl⟩
        exact (Witt.mem_blk j i).mp (hcj hi)
      · intro hy i hi
        exact (Witt.mem_blk j i).mpr (hy _ ⟨i, hi, rfl⟩)
    refine ⟨Witt.blk p, ⟨mem_image_of_mem _ (mem_range.mpr hp), (key p hp).mpr rfl⟩, ?_⟩
    rintro b ⟨hb, hcb⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [(key j (mem_range.mp hj)).mp hcb]
