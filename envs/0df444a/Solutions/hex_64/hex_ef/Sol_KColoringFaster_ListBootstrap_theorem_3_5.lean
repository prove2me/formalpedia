-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:08:24.338735+00:00
-- url     : https://prove2.me/submissions/51ef07df-e92c-4980-8c1a-8e8ba87daf4c

import Mathlib
import Definitions.hex_67.hex_15.Def_KCF_ZBX_4
import Definitions.hex_23.hex_a5.Def_KCF_PT_D

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def mskN (t : ℕ) (S : Finset ℕ) (p k : ℕ) : ℕ :=
  ∑ i ∈ range k, if 1 ≤ hasc cx Δ' d t (atIn S i) p then 2 ^ i else 0

theorem mskf_eq (t : ℕ) (S : Finset ℕ) (p k : ℕ) : mskf cx Δ' d t S p k = (mskN cx Δ' d t S p k : ℤ) := by
  unfold mskf mskN hasf; push_cast
  apply sum_congr rfl; intro i _; split_ifs <;> simp

theorem mskN_lt (t : ℕ) (S : Finset ℕ) (p k : ℕ) : mskN cx Δ' d t S p k < 2 ^ k := by
  have h1 : mskN cx Δ' d t S p k ≤ ∑ i ∈ range k, 2 ^ i := by
    unfold mskN; apply sum_le_sum; intro i _; split_ifs <;> simp
  have h2 : ∑ i ∈ range k, 2 ^ i < 2 ^ k := Nat.geomSum_lt le_rfl (fun i hi => mem_range.1 hi)
  omega

noncomputable def dxN (t p : ℕ) : ℕ := mskN cx Δ' d t (CS cx Δ' d 0) p (CS cx Δ' d 0).card
noncomputable def sxN (t p : ℕ) : ℕ := mskN cx Δ' d t (CS cx Δ' d 1) p (CS cx Δ' d 1).card

structure GR (σ : ℕ → ℤ) : Prop where
  base : Base cx σ
  r23 : σ 23 = NE cx.I
  own : ∀ e < NE cx.I, σ (cx.ar 11 e) = own cx.I e
  col : ∀ e < NE cx.I, σ (cx.ar 12 e) = val cx.I e
  fst : Arr cx 13 (NE cx.I) (firstf cx) σ
  cls : Arr cx 5 cx.I.n (clsf cx Δ' d) σ
  off : ∀ u < cx.I.n, σ (cx.ar 0 u) = cx.iB + offN cx.I u
  sz : ∀ u < cx.I.n, σ (cx.ar 1 u) = szN cx.I u
  l0 : Arr cx 14 (CS cx Δ' d 0).card (fun i => (atIn (CS cx Δ' d 0) i : ℤ)) σ
  r27 : σ 27 = (CS cx Δ' d 0).card
  l1 : Arr cx 16 (CS cx Δ' d 1).card (fun i => (atIn (CS cx Δ' d 1) i : ℤ)) σ
  r28 : σ 28 = (CS cx Δ' d 1).card
  l2 : Arr cx 21 (CS cx Δ' d 2).card (fun i => (atIn (CS cx Δ' d 2) i : ℤ)) σ
  r29 : σ 29 = (CS cx Δ' d 2).card
  pw : Arr cx 18 (cx.I.n + 1) (fun i => (2 : ℤ) ^ i) σ
  r32 : σ 32 = 2 ^ (CS cx Δ' d 0).card
  r34 : σ 34 = 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card)
  r30 : σ 30 = prodf cx Δ' d (CS cx Δ' d 2).card
  r33 : σ 33 = cx.Z + 64 * cx.L

theorem GR.fr {σ1 σ : ℕ → ℤ} {S : ℕ → Prop} (h : GR cx Δ' d σ1) (hF : Fr σ1 S σ)
    (hS : ∀ a, S a → (35 ≤ a ∧ a < 64 ∧ a ≠ 53) ∨ a = 31 ∨ cx.ar 22 0 ≤ a) : GR cx Δ' d σ := by
  have hZ := cx.Z_eq; have hNE := cx.NE_le; have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1; have hc2 := CS_card_le cx Δ' d 2
  have g : ∀ a, (a < 35 ∧ a ≠ 31) ∨ (64 ≤ a ∧ a < cx.ar 22 0) → σ a = σ1 a := fun a ha => hF a (fun h' => by
    have := hS a h'; unfold Cx.ar at *; omega)
  have ga : ∀ j i, j < 22 → i < cx.L → σ (cx.ar j i) = σ1 (cx.ar j i) := fun j i hj hi =>
    g _ (Or.inr (by unfold Cx.ar; constructor <;> nlinarith))
  exact ⟨h.base.transfer (fun a ha => g a (by unfold Wr at ha; unfold Cx.ar; omega)),
    (g 23 (by omega)).trans h.r23,
    fun e he => (ga 11 e (by norm_num) (by omega)).trans (h.own e he),
    fun e he => (ga 12 e (by norm_num) (by omega)).trans (h.col e he),
    fun e he => (ga 13 e (by norm_num) (by omega)).trans (h.fst e he),
    fun e he => (ga 5 e (by norm_num) (by omega)).trans (h.cls e he),
    fun e he => (ga 0 e (by norm_num) (by omega)).trans (h.off e he),
    fun e he => (ga 1 e (by norm_num) (by omega)).trans (h.sz e he),
    fun e he => (ga 14 e (by norm_num) (by omega)).trans (h.l0 e he),
    (g 27 (by omega)).trans h.r27,
    fun e he => (ga 16 e (by norm_num) (by omega)).trans (h.l1 e he),
    (g 28 (by omega)).trans h.r28,
    fun e he => (ga 21 e (by norm_num) (by omega)).trans (h.l2 e he),
    (g 29 (by omega)).trans h.r29,
    fun e he => (ga 18 e (by norm_num) (by omega)).trans (h.pw e he),
    (g 32 (by omega)).trans h.r32, (g 34 (by omega)).trans h.r34, (g 30 (by omega)).trans h.r30,
    (g 33 (by omega)).trans h.r33⟩

theorem GR.rc {σ : ℕ → ℤ} (h : GR cx Δ' d σ) : RC cx Δ' d σ := ⟨h.base, h.r27, h.r28, h.l0, h.l1, h.pw⟩

noncomputable def Tvf (Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (t0 : ℕ) : ℕ → ℕ → ℕ → ℤ := fun p t x =>
  if p < NE cx.I ∧ IsFirst cx.I p ∧ t < 2 ^ (CS cx Δ' d 1).card ∧ x < 2 ^ (CS cx Δ' d 0).card ∧
    bits t ⊆ bits (sxN cx Δ' d t0 p) then Z t0 p (CS cx Δ' d 0).card t x else 0

def condf (Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (t0 : ℕ) : Prop :=
  1 ≤ prpf cx Δ' d t0 * ∏ v ∈ range cx.I.n, okf cx Δ' d t0 v ∧
    1 ≤ Hs cx Δ' d (Tvf cx Δ' d Z t0) (sxN cx Δ' d t0)

def SB0 (a : ℕ) : Prop :=
  (35 ≤ a ∧ a < 64 ∧ a ≠ 53) ∨ Sl cx 22 a ∨ Sl cx 24 a ∨ Sl cx 26 a ∨ Sl cx 27 a ∨ Sl cx 28 a

def SB (t0 : ℕ) (a : ℕ) : Prop :=
  (35 ≤ a ∧ a < 64 ∧ a ≠ 53) ∨ a = 31 ∨ Sl cx 22 a ∨ Sl cx 24 a ∨ Sl cx 26 a ∨ Sl cx 27 a ∨ Sl cx 28 a ∨
    (TB0 cx Δ' d t0 ≤ a ∧ a < TB0 cx Δ' d (t0 + 1))

noncomputable def BODYc (t0 : ℕ) : ℕ :=
  (2 + forCost (CS cx Δ' d 2).card 1 55) +
  ((2 + forCost (CS cx Δ' d 2).card 1 (forCost (CS cx Δ' d 2).card 1 78)) +
  (forCost (NE cx.I) 1 (2 + (9 + forCost (CS cx Δ' d 2).card 1 69) + 9) +
  (forCost cx.I.n 1 (NEc (NE cx.I)) +
  (forCost (NE cx.I) 1 (COLBc cx.I.n (NE cx.I)) +
  (TABc cx Δ' d (CS cx Δ' d 0).card (CS cx Δ' d 1).card (sxN cx Δ' d t0) (NE cx.I) +
  (HSUMc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (NE cx.I)
      (fun x => (TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)).card) + 10))))))

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

variable (cx : Cx) (Δ' d : ℕ)

theorem prpf_01 (t : ℕ) : B01 (prpf cx Δ' d t) :=
  B01_prod fun a _ => B01_prod fun b _ => prf_01 cx Δ' d t a b

theorem okf_01 (t v : ℕ) : B01 (okf cx Δ' d t v) := by
  unfold okf; split_ifs <;> simp [B01]

set_option maxHeartbeats 2000000 in
theorem body_ht {C D : ℕ} (hRm : Room cx C D) (Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (t0 : ℕ)
    (ht0 : t0 < pre cx Δ' d (CS cx Δ' d 2).card)
    (hZ : ∀ p < NE cx.I, IsFirst cx.I p → ZTab cx Δ' d (dxN cx Δ' d t0 p) (sxN cx Δ' d t0 p) (Z t0 p))
    (hbW : TB0 cx Δ' d (t0 + 1) < 2 ^ cx.W) (σ0 : ℕ → ℤ) (hG : GR cx Δ' d σ0) (h53 : σ0 53 = t0)
    (hfresh : ∀ a, TB0 cx Δ' d t0 ≤ a → σ0 a = 0) :
    SHT cx.W BODY (· = σ0)
      (fun σ => Fr σ0 (SB cx Δ' d t0) σ ∧ σ 31 = if condf cx Δ' d Z t0 then 1 else σ0 31) (BODYc cx Δ' d t0) := by
  have hZe := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  have hTB1 : TB0 cx Δ' d (t0 + 1) = TBp cx Δ' d t0 cx.L := by unfold TB0 TBp; ring
  have hTB0 : cx.ar 64 0 ≤ TB0 cx Δ' d t0 := by unfold TB0 Cx.ar; omega
  have hSB : ∀ a, SB cx Δ' d t0 a → (35 ≤ a ∧ a < 64 ∧ a ≠ 53) ∨ a = 31 ∨ cx.ar 22 0 ≤ a := by
    intro a ha; unfold SB Sl at ha; unfold Cx.ar at ha hTB0 ⊢
    rcases ha with h | h | h | h | h | h | h | h
    · left; exact h
    · right; left; exact h
    all_goals right; right; nlinarith [h.1]
  have hSB0 : ∀ a, SB0 cx a → SB cx Δ' d t0 a := fun a ha => by
    unfold SB0 at ha; unfold SB; rcases ha with h | h | h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]
  have hB0r : ∀ a, SB0 cx a → a < TB0 cx Δ' d t0 := fun a ha => by
    unfold SB0 Sl at ha; unfold Cx.ar at ha hTB0
    rcases ha with h | h | h | h | h | h <;> [omega; nlinarith [h.2]; nlinarith [h.2]; nlinarith [h.2];
      nlinarith [h.2]; nlinarith [h.2]]

  have fDec : ∀ a, SDec cx a → SB0 cx a := fun a ha => by
    unfold SDec at ha; unfold SB0; rcases ha with h | h | h
    · left; omega
    · left; omega
    · right; left; exact h
  have fPrp : ∀ a, SPrp a → SB0 cx a := fun a ha => by unfold SPrp at ha; unfold SB0; left; omega
  have fInr : ∀ a, SInr cx a → SB0 cx a := fun a ha => by
    unfold SInr at ha; unfold SB0; rcases ha with h | h
    · left; omega
    · right; right; left; exact h
  have fNe : ∀ a, SNe a → SB0 cx a := fun a ha => by unfold SNe at ha; unfold SB0; left; omega
  have fCols : ∀ a, SCols cx a → SB0 cx a := fun a ha => by
    unfold SCols at ha; unfold SB0; rcases ha with h | h | h
    · left; omega
    · right; right; right; left; exact h
    · right; right; right; right; left; exact h
  have hnSl : ∀ j j' i, i < cx.L → j ≠ j' → ¬ Sl cx j' (cx.ar j i) := fun j j' i hi h => not_Sl_ar cx hi h
  have hrg : ∀ j i, i < cx.L → 64 ≤ cx.ar j i := fun j i _ => by unfold Cx.ar; omega
  simp only [BODY, St.seqs]

  refine SHT.seq (dec_ht cx Δ' d hRm σ0 hG.base t0 ht0 h53 hG.r29 hG.l2 hG.off hG.sz) ?_
  refine SHT.pin ?_; rintro σ1 ⟨hF1, hcz1⟩
  have hF1' : Fr σ0 (SB0 cx) σ1 := hF1.mono fDec
  have hG1 := hG.fr cx Δ' d hF1' (fun a ha => hSB a (hSB0 a ha))

  refine SHT.seq (proper_ht cx Δ' d hRm σ1 hG1.base t0 hG1.r29 hG1.l2 hcz1) ?_
  refine SHT.pin ?_; rintro σ2 ⟨hF2, h55⟩
  have hF2' : Fr σ0 (SB0 cx) σ2 := Fr.ext hF1' hF2 fPrp
  have hG2 := hG.fr cx Δ' d hF2' (fun a ha => hSB a (hSB0 a ha))
  have hcz2 := hcz1.fr hF2 (fun i hi => by unfold SPrp; have := hrg 22 i (by have := CS_card_le cx Δ' d 2; omega); omega)

  refine SHT.seq (inr_ht cx Δ' d hRm σ2 hG2.base t0 hG2.r23 hG2.r29 hG2.l2 hcz2 hG2.own hG2.col) ?_
  refine SHT.pin ?_; rintro σ3 ⟨hF3, hrf3⟩
  have hF3' : Fr σ0 (SB0 cx) σ3 := Fr.ext hF2' hF3 fInr
  have hG3 := hG.fr cx Δ' d hF3' (fun a ha => hSB a (hSB0 a ha))
  have h55_3 : σ3 55 = prpf cx Δ' d t0 := by rw [hF3 55 (by unfold SInr Sl Cx.ar; omega)]; exact h55

  refine SHT.seq (nonemp_ht cx Δ' d hRm σ3 hG3.base t0 _ h55_3 (prpf_01 cx Δ' d t0) hG3.r23 hG3.cls hG3.own hrf3) ?_
  refine SHT.pin ?_; rintro σ4 ⟨hF4, h55_4⟩
  have hF4' : Fr σ0 (SB0 cx) σ4 := Fr.ext hF3' hF4 fNe
  have hG4 := hG.fr cx Δ' d hF4' (fun a ha => hSB a (hSB0 a ha))
  have hrf4 := hrf3.fr hF4 (fun i hi => by unfold SNe; have := hrg 24 i (by omega); omega)

  refine SHT.seq (cols_ht cx Δ' d hRm σ4 t0 ⟨hG4.base, hG4.r23, hG4.own, hG4.col, hrf4, hG4.pw⟩
    hG4.r27 hG4.r28 hG4.l0 hG4.l1) ?_
  refine SHT.pin ?_; rintro σ5 ⟨hF5, hdx5, hsx5⟩
  have hF5' : Fr σ0 (SB0 cx) σ5 := Fr.ext hF4' hF5 fCols
  have hG5 := hG.fr cx Δ' d hF5' (fun a ha => hSB a (hSB0 a ha))
  have h55_5 : σ5 55 = prpf cx Δ' d t0 * ∏ v ∈ range cx.I.n, okf cx Δ' d t0 v := by
    rw [hF5 55 (by unfold SCols Sl Cx.ar; omega)]; exact h55_4
  have h53_5 : σ5 53 = t0 := by rw [hF5' 53 (by unfold SB0 Sl Cx.ar; omega)]; exact h53
  have hfr5 : ∀ a, TB0 cx Δ' d t0 ≤ a → σ5 a = 0 := fun a ha => by
    rw [hF5' a (fun h => by have := hB0r a h; omega)]; exact hfresh a ha
  have hdxN : Arr cx 26 (NE cx.I) (fun p => (dxN cx Δ' d t0 p : ℤ)) σ5 := fun p hp => by
    rw [hdx5 p hp]; unfold dxf dxN; rw [mskf_eq]
  have hsxN : Arr cx 27 (NE cx.I) (fun p => (sxN cx Δ' d t0 p : ℤ)) σ5 := fun p hp => by
    rw [hsx5 p hp]; unfold sxf sxN; rw [mskf_eq]

  have hbWL : TBp cx Δ' d t0 cx.L < 2 ^ cx.W := hTB1 ▸ hbW
  refine SHT.seq (tables_ht cx Δ' d hRm t0 (dxN cx Δ' d t0) (sxN cx Δ' d t0) (Z t0)
    (fun p _ => mskN_lt cx Δ' d t0 _ p _) (fun p _ => mskN_lt cx Δ' d t0 _ p _) hZ σ5 hG5.rc hG5.r23 hG5.r32
    hG5.r33 h53_5 hG5.r34 hG5.fst hdxN hsxN hbWL hfr5) ?_
  refine SHT.pin ?_; rintro σ6 ⟨hF6, htab⟩
  have hTBN : TBp cx Δ' d t0 (NE cx.I) ≤ TB0 cx Δ' d (t0 + 1) := by
    rw [hTB1]; unfold TBp; have := Nat.mul_le_mul_right (2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card))
      (show t0 * cx.L + NE cx.I ≤ t0 * cx.L + cx.L by omega); omega
  have fTab : ∀ a, STABS cx Δ' d t0 a → SB cx Δ' d t0 a := fun a ha => by
    unfold STABS at ha; unfold SB; rcases ha with h | h | h | h
    · left; omega
    · left; omega
    · right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; exact ⟨h.1, by omega⟩
  have hF6' : Fr σ0 (SB cx Δ' d t0) σ6 := Fr.ext (hF5'.mono hSB0) hF6 fTab
  have hG6 := hG.fr cx Δ' d hF6' hSB
  have h55_6 : σ6 55 = prpf cx Δ' d t0 * ∏ v ∈ range cx.I.n, okf cx Δ' d t0 v := by
    rw [hF6 55 (by unfold STABS Sl Cx.ar TB0; omega)]; exact h55_5
  have h53_6 : σ6 53 = t0 := by rw [hF6 53 (by unfold STABS Sl Cx.ar TB0; omega)]; exact h53_5
  have h31_6 : σ6 31 = σ0 31 := by
    rw [hF6 31 (by unfold STABS Sl Cx.ar TB0; omega), hF5' 31 (by unfold SB0 Sl Cx.ar; omega)]
  have hsx6 := hsxN.fr hF6 (fun i hi => by
    unfold STABS; have := hrg 27 i (by omega)
    intro h; rcases h with h | h | h | h
    · omega
    · omega
    · exact hnSl 27 28 i (by omega) (by norm_num) h
    · unfold TB0 Cx.ar at h; omega)
  have hHR6 : HR cx Δ' d t0 (sxN cx Δ' d t0) (Tvf cx Δ' d Z t0) σ6 :=
    ⟨hG6.rc, hG6.r23, hG6.r32, hG6.r33, hG6.r34, h53_6, hG6.fst, hsx6, fun p hp hf t ht x hx => by
      rw [htab p hp hf t ht x hx]; unfold Tvf; simp only [hp, hf, ht, hx, true_and]⟩
  have hTv : ∀ p t x, 0 ≤ Tvf cx Δ' d Z t0 p t x ∧ Tvf cx Δ' d Z t0 p t x ≤ 2 ^ (CS cx Δ' d 0).card := by
    intro p t x; unfold Tvf; split_ifs with h
    · exact (hZ p h.1 h.2.1).zb _ le_rfl t h.2.2.1 x h.2.2.2.1
    · exact ⟨le_rfl, by positivity⟩

  have hHS : ∀ a, SHS cx a → (35 ≤ a ∧ a < 64 ∧ a ≠ 53) ∨ Sl cx 28 a := by
    intro a ha; unfold SHS SHX SHTAU SPB STM STL at ha
    by_cases h28 : Sl cx 28 a
    · right; exact h28
    · left; simp only [h28, or_false] at ha; omega
  refine SHT.seq (hsum_ht cx Δ' d hRm t0 (sxN cx Δ' d t0) (Tvf cx Δ' d Z t0) hTv
    (fun p _ => mskN_lt cx Δ' d t0 _ p _) hbWL (fun σ => Fr σ6 (SHS cx) σ)
    (fun σ1 σ h1 h2 => Fr.ext h1 h2 (fun a ha => ha))
    (fun σ h => hHR6.fr cx Δ' d h hHS) |>.mono (fun σ h => by rw [h]; exact Fr.rfl') (fun σ h => h) le_rfl) ?_
  refine SHT.pin ?_; rintro σ7 ⟨hF7, h45⟩
  have fHS : ∀ a, SHS cx a → SB cx Δ' d t0 a := fun a ha => by
    rcases hHS a ha with h | h
    · left; exact h
    · unfold SB; right; right; right; right; right; right; left; exact h
  have hF7' : Fr σ0 (SB cx Δ' d t0) σ7 := Fr.ext hF6' hF7 fHS
  have h55_7 : σ7 55 = prpf cx Δ' d t0 * ∏ v ∈ range cx.I.n, okf cx Δ' d t0 v := by
    rw [hF7 55 (fun h => by unfold SHS SHX SHTAU SPB STM STL Sl Cx.ar at h; omega)]; exact h55_6
  have h31_7 : σ7 31 = σ0 31 := by
    rw [hF7 31 (fun h => by unfold SHS SHX SHTAU SPB STM STL Sl Cx.ar at h; omega)]; exact h31_6
  have hW1 : 1 < 2 ^ cx.W := by omega

  have hP01 : B01 (prpf cx Δ' d t0 * ∏ v ∈ range cx.I.n, okf cx Δ' d t0 v) :=
    (prpf_01 cx Δ' d t0).mul (B01_prod fun v _ => okf_01 cx Δ' d t0 v)
  have e55 : EV cx.W σ7 (.v 55) (prpf cx Δ' d t0 * ∏ v ∈ range cx.I.n, okf cx Δ' d t0 v) :=
    EV.v (by norm_num) h55_7
  refine (SHT.ite (T1 := 6) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ h => ⟨(EV.c1 (W := cx.W) (σ := σ) hW1).1, by rw [h]; exact e55.1⟩) ?_ ?_).cost_le ?_
  · refine SHT.pin ?_; rintro σ8 ⟨hσ8, hc⟩
    rw [hσ8] at hc ⊢; simp only [Ex.eval] at hc; rw [h55_7] at hc
    refine (SHT.ite (T1 := 2) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ h => ⟨(EV.c1 (W := cx.W) (σ := σ) hW1).1, by rw [h]; norm_num [Ex.ok]⟩) ?_ ?_).cost_le (by simp [Ex.size])
    · apply SHT.asgV (by simp [Ex.depth])
      rintro σ ⟨hσ, hc2⟩
      rw [hσ] at hc2 ⊢; simp only [Ex.eval] at hc2; rw [h45] at hc2
      refine ⟨by norm_num, 1, EV.c1 hW1, hF7'.upd (by unfold SB; omega) _, ?_⟩
      rw [Function.update_self, if_pos ⟨by simpa using hc, by simpa using hc2⟩]
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ ⟨hσ, hc2⟩
      rw [hσ] at hc2 ⊢; simp only [Ex.eval] at hc2; rw [h45] at hc2
      refine ⟨hF7', ?_⟩
      rw [h31_7, if_neg (fun h => hc2 (by simpa using h.2))]
  · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
    rintro σ ⟨hσ, hc⟩
    rw [hσ] at hc ⊢; simp only [Ex.eval] at hc; rw [h55_7] at hc
    refine ⟨hF7', ?_⟩
    rw [h31_7, if_neg (fun h => hc (by simpa using h.1))]
  · simp [Ex.size]

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

variable (cx : Cx) (Δ' d : ℕ)

theorem GR.fr2 {σ1 σ : ℕ → ℤ} {S : ℕ → Prop} (h : GR cx Δ' d σ1) (hF : Fr σ1 S σ)
    (hS : ∀ a, S a → (35 ≤ a ∧ a < 64) ∨ a = 31 ∨ cx.ar 22 0 ≤ a) : GR cx Δ' d σ := by
  have hZ := cx.Z_eq; have hNE := cx.NE_le; have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1; have hc2 := CS_card_le cx Δ' d 2
  have g : ∀ a, (a < 35 ∧ a ≠ 31) ∨ (64 ≤ a ∧ a < cx.ar 22 0) → σ a = σ1 a := fun a ha => hF a (fun h' => by
    have := hS a h'; unfold Cx.ar at *; omega)
  have ga : ∀ j i, j < 22 → i < cx.L → σ (cx.ar j i) = σ1 (cx.ar j i) := fun j i hj hi =>
    g _ (Or.inr (by unfold Cx.ar; constructor <;> nlinarith))
  exact ⟨h.base.transfer (fun a ha => g a (by unfold Wr at ha; unfold Cx.ar; omega)),
    (g 23 (by omega)).trans h.r23,
    fun e he => (ga 11 e (by norm_num) (by omega)).trans (h.own e he),
    fun e he => (ga 12 e (by norm_num) (by omega)).trans (h.col e he),
    fun e he => (ga 13 e (by norm_num) (by omega)).trans (h.fst e he),
    fun e he => (ga 5 e (by norm_num) (by omega)).trans (h.cls e he),
    fun e he => (ga 0 e (by norm_num) (by omega)).trans (h.off e he),
    fun e he => (ga 1 e (by norm_num) (by omega)).trans (h.sz e he),
    fun e he => (ga 14 e (by norm_num) (by omega)).trans (h.l0 e he),
    (g 27 (by omega)).trans h.r27,
    fun e he => (ga 16 e (by norm_num) (by omega)).trans (h.l1 e he),
    (g 28 (by omega)).trans h.r28,
    fun e he => (ga 21 e (by norm_num) (by omega)).trans (h.l2 e he),
    (g 29 (by omega)).trans h.r29,
    fun e he => (ga 18 e (by norm_num) (by omega)).trans (h.pw e he),
    (g 32 (by omega)).trans h.r32, (g 34 (by omega)).trans h.r34, (g 30 (by omega)).trans h.r30,
    (g 33 (by omega)).trans h.r33⟩

theorem TB0_mono {a b : ℕ} (h : a ≤ b) : TB0 cx Δ' d a ≤ TB0 cx Δ' d b := by
  unfold TB0; have := Nat.mul_le_mul_right (2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card))
    (Nat.mul_le_mul_right cx.L h); omega

theorem SB_lt (t0 a : ℕ) (h : SB cx Δ' d t0 a) : a < TB0 cx Δ' d (t0 + 1) := by
  have hTB0 : cx.ar 64 0 ≤ TB0 cx Δ' d t0 := by unfold TB0 Cx.ar; omega
  have hm := TB0_mono cx Δ' d (Nat.le_add_right t0 1); have := cx.Z_eq
  unfold SB Sl at h; unfold Cx.ar at hTB0 h
  rcases h with h | h | h | h | h | h | h | h <;> (try norm_num at h) <;> omega

theorem SB_sub (t0 a : ℕ) (h : SB cx Δ' d t0 a) : (35 ≤ a ∧ a < 64) ∨ a = 31 ∨ cx.ar 22 0 ≤ a := by
  have hTB0 : cx.ar 64 0 ≤ TB0 cx Δ' d t0 := by unfold TB0 Cx.ar; omega
  unfold SB Sl at h; unfold Cx.ar at hTB0 h ⊢
  rcases h with h | h | h | h | h | h | h | h <;> (try norm_num at h) <;> omega

def LInv (Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  GR cx Δ' d σ ∧ σ 31 = (if ∃ t < j, condf cx Δ' d Z t then 1 else 0) ∧ ∀ a, TB0 cx Δ' d j ≤ a → σ a = 0

theorem loop_ht {C D : ℕ} (hRm : Room cx C D) (Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ)
    (hZ : ∀ t0 < pre cx Δ' d (CS cx Δ' d 2).card, ∀ p < NE cx.I, IsFirst cx.I p →
      ZTab cx Δ' d (dxN cx Δ' d t0 p) (sxN cx Δ' d t0 p) (Z t0 p))
    (hbW : TB0 cx Δ' d (pre cx Δ' d (CS cx Δ' d 2).card) < 2 ^ cx.W) :
    SHT cx.W (St.forL 53 (.v 30) BODY)
      (fun σ => GR cx Δ' d σ ∧ σ 31 = 0 ∧ ∀ a, TB0 cx Δ' d 0 ≤ a → σ a = 0)
      (fun σ => GR cx Δ' d σ ∧ σ 31 = if ∃ t < pre cx Δ' d (CS cx Δ' d 2).card, condf cx Δ' d Z t then 1 else 0)
      (forCostV (pre cx Δ' d (CS cx Δ' d 2).card) 1 (BODYc cx Δ' d)) := by
  set N := pre cx Δ' d (CS cx Δ' d 2).card with hN
  have hZe := cx.Z_eq
  have hNW : N + 2 < 2 ^ cx.W := by
    have hL1 : 1 ≤ cx.L := by have := cx.L_ge; omega
    have : N ≤ N * cx.L * 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _) |>.trans' (Nat.le_mul_of_pos_right _ hL1)
    unfold TB0 at hbW; omega
  have h53 : (53 : ℕ) < TB0 cx Δ' d 0 := by unfold TB0; omega
  have h31 : (31 : ℕ) < TB0 cx Δ' d 0 := by unfold TB0; omega
  refine (SHT.forLV N (LInv cx Δ' d Z) (BODYc cx Δ' d) (by norm_num) (by simp [Ex.depth]) hNW ?_ ?_ ?_ ?_).mono
    (fun σ h => h) (fun σ h => ⟨h.1.1, h.1.2.1⟩) (by simp [Ex.size])
  · rintro σ ⟨hG, h31', hfr⟩
    refine ⟨hG.fr2 cx Δ' d (S := fun a => a = 53) (fun a ha => upd_ne ha) (fun a ha => Or.inl (by omega)), ?_, ?_⟩
    · rw [upd_ne (by norm_num), h31']; simp
    · intro a ha; rw [upd_ne (by omega)]; exact hfr a ha
  · rintro j σ _ ⟨hG, _, _⟩
    have h30 : σ 30 = ((N : ℕ) : ℤ) := by rw [hG.r30, prodf_eq]
    exact EV.v (by norm_num) h30
  · rintro j σ z ⟨hG, h31', hfr⟩
    refine ⟨hG.fr2 cx Δ' d (S := fun a => a = 53) (fun a ha => upd_ne ha) (fun a ha => Or.inl (by omega)), ?_, ?_⟩
    · rw [upd_ne (by norm_num), h31']
    · intro a ha; rw [upd_ne (by have := TB0_mono cx Δ' d (Nat.zero_le j); omega)]; exact hfr a ha
  · intro j hj
    refine SHT.pin ?_; rintro σ0 ⟨⟨hG, h31', hfr⟩, h53'⟩
    have hbj : TB0 cx Δ' d (j + 1) < 2 ^ cx.W := lt_of_le_of_lt (TB0_mono cx Δ' d hj) hbW
    refine (body_ht cx Δ' d hRm Z j hj (hZ j hj) hbj σ0 hG h53' hfr).mono (fun σ h => h) ?_ le_rfl
    rintro σ ⟨hF, h31s⟩
    have hmj := TB0_mono cx Δ' d (Nat.le_add_right j 1)
    refine ⟨⟨hG.fr2 cx Δ' d hF (SB_sub cx Δ' d j), ?_, ?_⟩, ?_⟩
    · rw [h31s, h31']
      by_cases hc : condf cx Δ' d Z j
      · rw [if_pos hc, if_pos ⟨j, by omega, hc⟩]
      · rw [if_neg hc]
        congr 1; apply propext; constructor
        · rintro ⟨t, ht, h⟩; exact ⟨t, by omega, h⟩
        · rintro ⟨t, ht, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
          · exact ⟨t, ht, h⟩
          · exact absurd h hc
    · intro a ha
      rw [hF a (fun h => by have := SB_lt cx Δ' d j a h; omega)]; exact hfr a (by omega)
    · rw [hF 53 (fun h => by
        unfold SB Sl at h; have : cx.ar 64 0 ≤ TB0 cx Δ' d j := by unfold TB0 Cx.ar; omega
        unfold Cx.ar at this h; rcases h with h | h | h | h | h | h | h | h <;> (try norm_num at h) <;> omega)]
      exact h53'

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM CongruencyTU

theorem PA.upd_lt {cx : Cx} {v m : ℕ} {σ : ℕ → ℤ} (h : PA cx v m σ) {a : ℕ} (ha : a < cx.Z) (z : ℤ) :
    PA cx v m (Function.update σ a z) := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.off u hu
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.sz u hu
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.own e he
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.col e he

noncomputable def PVBc (s : ℕ) : ℕ := 9 + (3 + (9 + (10 + (forCost s 1 PKB.cost + 6))))

noncomputable def PARSEc (cx : Cx) : ℕ := 19 + forCostV cx.I.n 1 (fun v => PVBc (szN cx.I v))

theorem pvb_ht (cx : Cx) (hR : RoomA cx) (σ0 : ℕ → ℤ) (v : ℕ) (hv : v < cx.I.n) :
    SHT cx.W PVB (fun σ => PIv cx σ0 v σ ∧ σ 45 = v) (fun σ => PIv cx σ0 (v + 1) σ ∧ σ 45 = v)
      (PVBc (szN cx.I v)) := by
  have hR' := hR; unfold RoomA at hR'
  have hZ := cx.Z_eq; have hiB := cx.iB_eq
  have hoff := cx.offN_lt v hv
  have heN := cx.eN_le (v + 1) hv; rw [eN_succ] at heN
  have hnL := cx.n_le_L
  have hW1 : 1 < 2 ^ cx.W := by omega
  have hsz := encList_size cx.I v hv
  set s := szN cx.I v with hs

  let P1 : (ℕ → ℤ) → Prop := fun σ => (PIv cx σ0 v σ ∧ σ 45 = v) ∧ σ (cx.ar 0 v) = cx.iB + offN cx.I v
  have s1 : SHT cx.W (.wr (AR 0 (.v 45)) (.v 51)) (fun σ => PIv cx σ0 v σ ∧ σ 45 = v) P1 9 := by
    refine (SHT.wrV (by simp [AR, Ex.depth]) (by simp [Ex.depth]) ?_).cost_le (by simp [AR, Ex.size])
    rintro σ ⟨⟨hB, hfr, h51, h23, hPA, hE⟩, h45⟩
    refine ⟨cx.ar 0 v, cx.iB + offN cx.I v, EV_AR hB (EV.v (by norm_num) h45) (by unfold Cx.ar; omega),
      EV.v (by norm_num) (by rw [h51]; try (push_cast; ring)), by unfold Cx.ar; omega, ?_⟩
    have hn : ∀ a, a < cx.Z → a ≠ cx.ar 0 v := fun a ha => by unfold Cx.ar; omega
    refine ⟨⟨⟨hB.upd _ _ (Or.inr (by unfold Cx.ar; omega)), fun a ha h1 h2 => ?_,
      by rw [upd_ne (hn _ (by omega))]; exact h51, by rw [upd_ne (hn _ (by omega))]; exact h23,
      hPA.upd (by omega) (by omega) _ _ (by unfold Cx.ar; omega),
      by rw [upd_ne (hn _ (by omega))]; exact hE⟩, by rw [upd_ne (hn _ (by omega))]; exact h45⟩,
      by rw [Function.update_self]; try (push_cast; ring)⟩
    rw [upd_ne (by unfold PX Cx.ar at ha; unfold Cx.ar; omega)]; exact hfr a ha h1 h2

  let P2 : (ℕ → ℤ) → Prop := fun σ => P1 σ ∧ σ 52 = s
  have s2 : SHT cx.W (.asg 52 (.rd (.v 51))) P1 P2 3 := by
    refine (SHT.asgV (by simp [Ex.depth]) ?_).cost_le (by simp [Ex.size])
    rintro σ ⟨⟨⟨hB, hfr, h51, h23, hPA, hE⟩, h45⟩, h0⟩
    refine ⟨by norm_num, s, EV.rd (EV.v (z := ((cx.iB + offN cx.I v : ℕ) : ℤ)) (by norm_num) (by rw [h51]; try (push_cast; ring)))
      (by omega) (by rw [hB.hin _ (by omega), hsz]), ?_⟩
    refine ⟨⟨⟨⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => ?_,
      by rw [upd_ne (by omega)]; exact h51, by rw [upd_ne (by omega)]; exact h23,
      hPA.upd (by omega) (by omega) _ _ (by unfold Cx.ar; omega),
      by rw [upd_ne (by omega)]; exact hE⟩, by rw [upd_ne (by omega)]; exact h45⟩,
      by rw [upd_ne (by unfold Cx.ar; omega)]; exact h0⟩, Function.update_self _ _ _⟩
    rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2

  let P3 : (ℕ → ℤ) → Prop := fun σ => P2 σ ∧ σ (cx.ar 1 v) = s
  have s3 : SHT cx.W (.wr (AR 1 (.v 45)) (.v 52)) P2 P3 9 := by
    refine (SHT.wrV (by simp [AR, Ex.depth]) (by simp [Ex.depth]) ?_).cost_le (by simp [AR, Ex.size])
    rintro σ ⟨⟨⟨⟨hB, hfr, h51, h23, hPA, hE⟩, h45⟩, h0⟩, h52⟩
    refine ⟨cx.ar 1 v, s, EV_AR hB (EV.v (by norm_num) h45) (by unfold Cx.ar; omega),
      EV.v (by norm_num) h52, by unfold Cx.ar; omega, ?_⟩
    have hn : ∀ a, a < cx.Z → a ≠ cx.ar 1 v := fun a ha => by unfold Cx.ar; omega
    refine ⟨⟨⟨⟨⟨hB.upd _ _ (Or.inr (by unfold Cx.ar; omega)), fun a ha h1 h2 => ?_,
      by rw [upd_ne (hn _ (by omega))]; exact h51, by rw [upd_ne (hn _ (by omega))]; exact h23,
      hPA.upd (by omega) (by omega) _ _ (by unfold Cx.ar; omega),
      by rw [upd_ne (hn _ (by omega))]; exact hE⟩, by rw [upd_ne (hn _ (by omega))]; exact h45⟩,
      by rw [upd_ne (by unfold Cx.ar; omega)]; exact h0⟩, by rw [upd_ne (hn _ (by omega))]; exact h52⟩,
      Function.update_self _ _ _⟩
    rw [upd_ne (by unfold PX Cx.ar at ha; unfold Cx.ar; omega)]; exact hfr a ha h1 h2

  have hP3 : ∀ σ, P3 σ → ∀ z : ℤ, EmpOK cx (v + 1) z → PIk cx σ0 v 0 (Function.update σ 25 z) := by
    rintro σ ⟨⟨⟨⟨⟨hB, hfr, h51, h23, hPA, hE⟩, h45⟩, h0⟩, h52⟩, h1⟩ z hz
    have hPA' : PA cx (v + 1) (eN cx.I v + 0) σ := ⟨fun u hu => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
        · exact hPA.off u h
        · exact h0,
      fun u hu => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
        · exact hPA.sz u h
        · exact h1,
      fun e he => hPA.own e (by omega), fun e he => hPA.col e (by omega)⟩
    exact ⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => by
        rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2,
      by rw [upd_ne (by omega)]; exact h45, by rw [upd_ne (by omega)]; exact h51,
      by rw [upd_ne (by omega)]; exact h52, by rw [upd_ne (by omega), h23]; try simp,
      hPA'.upd_lt (by omega) _, by rw [Function.update_self]; exact hz⟩

  have s4 : SHT cx.W (St.ifEq (.v 52) (.c 0) (.asg 25 (.c 1)) .skip) P3 (PIk cx σ0 v 0) 10 := by
    refine (SHT.ifEq (T1 := 2) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ h => ⟨by simp [Ex.ok], by simp [Ex.ok] <;> omega⟩) ?_ ?_).cost_le (by simp [Ex.size])
    · refine (SHT.asgV (by simp [Ex.depth]) ?_).cost_le (by simp [Ex.size])
      rintro σ ⟨h3, he⟩
      have h52 : σ 52 = s := h3.1.2
      simp only [Ex.eval] at he; rw [h52] at he
      have hs0 : s = 0 := by exact_mod_cast he
      refine ⟨by norm_num, 1, EV.c1 hW1, hP3 σ h3 1 ?_⟩
      unfold EmpOK; rw [if_pos ⟨v, by omega, hs0⟩]
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ ⟨h3, he⟩
      have h52 : σ 52 = s := h3.1.2
      have hE : EmpOK cx v (σ 25) := h3.1.1.1.1.2.2.2.2.2
      simp only [Ex.eval] at he; rw [h52] at he
      have hs0 : s ≠ 0 := fun h => he (by rw [h]; rfl)
      have := hP3 σ h3 (σ 25) (by
        unfold EmpOK at hE ⊢; rw [hE]
        congr 1; apply propext; constructor
        · rintro ⟨u, hu, h⟩; exact ⟨u, by omega, h⟩
        · rintro ⟨u, hu, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
          · exact ⟨u, hu, h⟩
          · exact absurd h hs0)
      rwa [Function.update_eq_self] at this

  have s5 : SHT cx.W (St.forL 46 (.v 52) PKB) (PIk cx σ0 v 0) (PIk cx σ0 v s) (forCost s 1 PKB.cost) := by
    refine (SHT.forL s (fun k σ => PIk cx σ0 v k σ) (Tb := PKB.cost) (by norm_num)
      (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).mono (fun σ h => h) (fun σ h => h.1) (by simp [Ex.size, PKB])
    · rintro σ ⟨hB, hfr, h45, h51, h52, h23, hPA, hE⟩
      exact ⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => by
          rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2,
          by rw [upd_ne (by omega)]; exact h45, by rw [upd_ne (by omega)]; exact h51,
          by rw [upd_ne (by omega)]; exact h52, by rw [upd_ne (by omega)]; exact h23,
          hPA.upd_lt (by omega) _, by rw [upd_ne (by omega)]; exact hE⟩
    · rintro j σ _ ⟨_, _, _, _, h52, _⟩
      exact EV.v (by norm_num) h52
    · rintro j σ z ⟨hB, hfr, h45, h51, h52, h23, hPA, hE⟩
      exact ⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => by
          rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2,
          by rw [upd_ne (by omega)]; exact h45, by rw [upd_ne (by omega)]; exact h51,
          by rw [upd_ne (by omega)]; exact h52, by rw [upd_ne (by omega)]; exact h23,
          hPA.upd_lt (by omega) _, by rw [upd_ne (by omega)]; exact hE⟩
    · intro j hj
      exact pkb_ht cx hR σ0 v j hv hj

  have s6 : SHT cx.W (.asg 51 (.add (.add (.v 51) (.c 1)) (.v 52)))
      (PIk cx σ0 v s) (fun σ => PIv cx σ0 (v + 1) σ ∧ σ 45 = v) 6 := by
    refine (SHT.asgV (by simp [Ex.depth]) ?_).cost_le (by simp [Ex.size])
    rintro σ ⟨hB, hfr, h45, h51, h52, h23, hPA, hE⟩
    have ho := offN_succ cx.I v
    refine ⟨by norm_num, ((cx.iB + offN cx.I (v + 1) : ℕ) : ℤ),
      EV.addN (EV.addN (EV.v (z := ((cx.iB + offN cx.I v : ℕ) : ℤ)) (by norm_num) (by rw [h51]; try (push_cast; ring))) (EV.one hW1) (by omega))
        (EV.v (by norm_num) h52) (by omega) |>.eq (by rw [ho]; push_cast; ring), ?_⟩
    have hEq : ((cx.iB + offN cx.I (v + 1) : ℕ) : ℤ) = cx.iB + offN cx.I (v + 1) := by push_cast; ring
    refine ⟨⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => by
        rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2,
      by rw [Function.update_self, hEq], by rw [upd_ne (by omega), h23, eN_succ]; push_cast; ring,
      ?_, by rw [upd_ne (by omega)]; exact hE⟩, by rw [upd_ne (by omega)]; exact h45⟩
    rw [eN_succ]; exact hPA.upd_lt (by omega) _
  exact (SHT.seq s1 (SHT.seq s2 (SHT.seq s3 (SHT.seq s4 (SHT.seq s5 s6))))).cost_le (by unfold PVBc; omega)

theorem parse_ht (cx : Cx) (hR : RoomA cx) (σ0 : ℕ → ℤ) (hpre : PreS (encList cx.I) σ0) :
    SHT cx.W PARSE (· = σ0) (fun σ => PIv cx σ0 cx.I.n σ ∧ σ 45 = cx.I.n) (PARSEc cx) := by
  have hR' := hR; unfold RoomA at hR'
  have hZ := cx.Z_eq; have hiB := cx.iB_eq
  have hnL := cx.n_le_L; have hLg := cx.L_ge
  have hW1 : 1 < 2 ^ cx.W := by omega
  obtain ⟨h16, h17, h18, hin, _⟩ := hpre
  have hLe : (encList cx.I).length = cx.L := rfl
  rw [hLe] at h16 h17 h18 hin
  have h17' : σ0 17 = cx.iB := h17
  have h18' : σ0 18 = cx.iB + cx.L := by rw [h18]; rfl
  have hin' : ∀ j < cx.L, σ0 (cx.iB + j) = (encList cx.I).getD j 0 := hin
  have hn0 : σ0 cx.iB = cx.I.n := by
    have := hin' 0 (by nlinarith); rw [Nat.add_zero] at this; rw [this, encList_getD_zero]

  let σ5 : ℕ → ℤ := Function.update (Function.update (Function.update (Function.update
    (Function.update σ0 21 cx.I.n) 22 cx.Z) 23 0) 25 0) 51 (cx.iB + offN cx.I 0)
  have i1 : SHT cx.W (.asg 21 (.rd (.v 17))) (· = σ0) (· = Function.update σ0 21 cx.I.n) 3 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    exact ⟨by norm_num, _, EV.rd (EV.v (z := ((cx.iB : ℕ) : ℤ)) (by norm_num) h17') (by omega) hn0, rfl⟩
  have i2 : SHT cx.W (.asg 22 (.add (.v 18) (.c 16))) (· = Function.update σ0 21 cx.I.n)
      (· = Function.update (Function.update σ0 21 cx.I.n) 22 cx.Z) 4 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    refine ⟨by norm_num, ((cx.iB + cx.L + 16 : ℕ) : ℤ),
      EV.addN (EV.v (z := ((cx.iB + cx.L : ℕ) : ℤ)) (by norm_num) (by rw [upd_ne (by norm_num), h18']; try (push_cast; ring)))
        (EV.eq (EV.c (z := 16) (by simp; omega)) (show (16:ℤ) = ((16:ℕ):ℤ) by norm_num)) (by omega), ?_⟩
    simp only [Cx.Z]; try (congr 1; push_cast; ring)
  have i3 : SHT cx.W (.asg 23 (.c 0)) (· = Function.update (Function.update σ0 21 cx.I.n) 22 cx.Z)
      (· = Function.update (Function.update (Function.update σ0 21 cx.I.n) 22 cx.Z) 23 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl; exact ⟨by norm_num, 0, EV.c0, rfl⟩
  have i4 : SHT cx.W (.asg 25 (.c 0)) (· = Function.update (Function.update (Function.update σ0 21 cx.I.n) 22 cx.Z) 23 0)
      (· = Function.update (Function.update (Function.update (Function.update σ0 21 cx.I.n) 22 cx.Z) 23 0) 25 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl; exact ⟨by norm_num, 0, EV.c0, rfl⟩
  have i5 : SHT cx.W (.asg 51 (.add (.add (.v 17) (.c 1)) (.mul (.v 21) (.v 21))))
      (· = Function.update (Function.update (Function.update (Function.update σ0 21 cx.I.n) 22 cx.Z) 23 0) 25 0)
      (· = σ5) 8 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    have hnn : cx.I.n * cx.I.n < cx.L := by omega
    refine ⟨by norm_num, ((cx.iB + 1 + cx.I.n * cx.I.n : ℕ) : ℤ),
      EV.addN (EV.addN (EV.v (z := ((cx.iB : ℕ) : ℤ)) (by norm_num) (by simp only [upd_ne (show (17:ℕ) ≠ 25 by norm_num),
        upd_ne (show (17:ℕ) ≠ 23 by norm_num), upd_ne (show (17:ℕ) ≠ 22 by norm_num),
        upd_ne (show (17:ℕ) ≠ 21 by norm_num), h17'])) (EV.one hW1) (by omega))
        (EV.mulN (EV.v (z := ((cx.I.n : ℕ) : ℤ)) (by norm_num) (by simp [upd_ne]))
          (EV.v (z := ((cx.I.n : ℕ) : ℤ)) (by norm_num) (by simp [upd_ne])) (by omega)) (by omega), ?_⟩
    simp only [σ5]; rw [offN_zero]; push_cast; ring_nf
  have sI : SHT cx.W INIT (· = σ0) (· = σ5) 19 := by
    unfold INIT; exact (SHT.seq i1 (SHT.seq i2 (SHT.seq i3 (SHT.seq i4 i5)))).cost_le (by norm_num)
  have hB5 : Base cx σ5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
    · simp only [σ5, upd_ne (show (16:ℕ) ≠ 51 by norm_num), upd_ne (show (16:ℕ) ≠ 25 by norm_num),
        upd_ne (show (16:ℕ) ≠ 23 by norm_num), upd_ne (show (16:ℕ) ≠ 22 by norm_num),
        upd_ne (show (16:ℕ) ≠ 21 by norm_num), h16]; try rfl
    · simp only [σ5, upd_ne (show (17:ℕ) ≠ 51 by norm_num), upd_ne (show (17:ℕ) ≠ 25 by norm_num),
        upd_ne (show (17:ℕ) ≠ 23 by norm_num), upd_ne (show (17:ℕ) ≠ 22 by norm_num),
        upd_ne (show (17:ℕ) ≠ 21 by norm_num), h17']
    · simp only [σ5, upd_ne (show (18:ℕ) ≠ 51 by norm_num), upd_ne (show (18:ℕ) ≠ 25 by norm_num),
        upd_ne (show (18:ℕ) ≠ 23 by norm_num), upd_ne (show (18:ℕ) ≠ 22 by norm_num),
        upd_ne (show (18:ℕ) ≠ 21 by norm_num), h18']
    · simp only [σ5, upd_ne (show (21:ℕ) ≠ 51 by norm_num), upd_ne (show (21:ℕ) ≠ 25 by norm_num),
        upd_ne (show (21:ℕ) ≠ 23 by norm_num), upd_ne (show (21:ℕ) ≠ 22 by norm_num), Function.update_self]
    · simp only [σ5, upd_ne (show (22:ℕ) ≠ 51 by norm_num), upd_ne (show (22:ℕ) ≠ 25 by norm_num),
        upd_ne (show (22:ℕ) ≠ 23 by norm_num), Function.update_self]
    · simp only [σ5]
      rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
      exact hin' j hj
  have hI0 : PIv cx σ0 0 σ5 := by
    refine ⟨hB5, fun a ha h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [σ5]; unfold PX at ha
      rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne h2, upd_ne h1]
    · simp only [σ5, Function.update_self]
    · simp only [σ5]; rw [upd_ne (by norm_num), upd_ne (by norm_num), Function.update_self]; simp [eN]
    · refine ⟨fun u hu => by omega, fun u hu => by omega, fun e he => ?_, fun e he => ?_⟩
      · simp [eN] at he
      · simp [eN] at he
    · simp only [σ5]; rw [upd_ne (by norm_num), Function.update_self]; unfold EmpOK; simp
  unfold PARSE
  suffices h : SHT cx.W (St.forL 45 (.v 21) PVB) (· = σ5) (fun σ => PIv cx σ0 cx.I.n σ ∧ σ 45 = cx.I.n)
      (forCostV cx.I.n 1 (fun v => PVBc (szN cx.I v))) from (SHT.seq sI h).cost_le (by unfold PARSEc; omega)
  refine (SHT.forLV cx.I.n (PIv cx σ0) (fun v => PVBc (szN cx.I v)) (by norm_num) (by simp [Ex.depth])
    (by omega) ?_ ?_ ?_ ?_).mono (fun σ h => h) (fun σ h => h) (by simp [Ex.size])
  · rintro σ rfl
    obtain ⟨hB, hfr, h51, h23, hPA, hE⟩ := hI0
    exact ⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => by
        rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2,
      by rw [upd_ne (by omega)]; exact h51, by rw [upd_ne (by omega)]; exact h23,
      hPA.upd_lt (by omega) _, by rw [upd_ne (by omega)]; exact hE⟩
  · rintro j σ _ ⟨hB, _⟩; exact EV.v (by norm_num) hB.h21
  · rintro j σ z ⟨hB, hfr, h51, h23, hPA, hE⟩
    exact ⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => by
        rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2,
      by rw [upd_ne (by omega)]; exact h51, by rw [upd_ne (by omega)]; exact h23,
      hPA.upd_lt (by omega) _, by rw [upd_ne (by omega)]; exact hE⟩
  · intro v hv; exact pvb_ht cx hR σ0 v hv

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM CongruencyTU
  KColoringFaster.TB

noncomputable def dB (cx : Cx) (Δ' C D : ℕ) : ℕ := (bestRec (scoref cx Δ' C) (-(C * cx.I.n : ℤ) - 1) D).2

noncomputable def MAINc (cx : Cx) (Δ' C D : ℕ) : ℕ :=
  PARSEc cx + (forCost (NE cx.I) 1 (2 + forCost (NE cx.I) 1 38 + 9) +
  (forCost cx.I.n 1 (2 + forCost cx.I.n 1 13 + 9) + (forCost cx.I.n 1 (40 + forCost cx.I.n 1 24 + 9) +
  (forCost cx.I.n 1 (2 + forCost cx.I.n 1 22 + 9) + ((2 + 6 + forCost D 1 (BESTBc cx.I.n)) +
  (FINALc cx.I.n + (SETUPc cx Δ' (dB cx Δ' C D) +
  (forCostV (pre cx Δ' (dB cx Δ' C D) (CS cx Δ' (dB cx Δ' C D) 2).card) 1 (BODYc cx Δ' (dB cx Δ' C D)) + 6))))))))

def KP (cx : Cx) (σ : ℕ → ℤ) : Prop :=
  PA cx cx.I.n (NE cx.I) σ ∧ σ 23 = NE cx.I ∧ ∀ a, cx.Z + 64 * cx.L ≤ a → σ a = 0

theorem KP.fr {cx : Cx} {σ1 σ : ℕ → ℤ} {S : ℕ → Prop} (h : KP cx σ1) (hF : Fr σ1 S σ)
    (hS : ∀ a, S a → (24 ≤ a ∧ a < 64) ∨ ∃ j, 2 ≤ j ∧ j < 64 ∧ j ≠ 11 ∧ j ≠ 12 ∧ Sl cx j a) : KP cx σ := by
  have hZ := cx.Z_eq; have hNE := cx.NE_le; have hnL := cx.n_le_L
  have g : ∀ j i, i < cx.L → (j = 0 ∨ j = 1 ∨ j = 11 ∨ j = 12) → σ (cx.ar j i) = σ1 (cx.ar j i) :=
    fun j i hi hj => hF _ (fun hs => by
      rcases hS _ hs with h' | ⟨k, hk2, hk64, hk11, hk12, hsl⟩
      · unfold Cx.ar at h'; omega
      · exact not_Sl_ar cx hi (j := j) (j' := k) (by omega) hsl)
  obtain ⟨hPA, h23, hfr⟩ := h
  refine ⟨⟨fun u hu => (g 0 u (by omega) (by omega)).trans (hPA.off u hu),
    fun u hu => (g 1 u (by omega) (by omega)).trans (hPA.sz u hu),
    fun e he => (g 11 e (by omega) (by omega)).trans (hPA.own e he),
    fun e he => (g 12 e (by omega) (by omega)).trans (hPA.col e he)⟩,
    (hF 23 (fun hs => by
      rcases hS _ hs with h' | ⟨k, _, _, _, _, hsl⟩
      · omega
      · unfold Sl Cx.ar at hsl; omega)).trans h23, fun a ha => ?_⟩
  rw [hF a (fun hs => by
    rcases hS _ hs with h' | ⟨k, _, hk64, _, _, hsl⟩
    · omega
    · unfold Sl Cx.ar at hsl
      have : (k + 1) * cx.L ≤ 64 * cx.L := Nat.mul_le_mul_right _ (by omega)
      omega)]
  exact hfr a ha

theorem arr_keep {cx : Cx} {j N : ℕ} {f : ℕ → ℤ} {σ1 σ : ℕ → ℤ} {S : ℕ → Prop} (h : Arr cx j N f σ1)
    (hN : N ≤ cx.L) (hF : Fr σ1 S σ) (hS : ∀ a, S a → a < 64 ∨ ∃ k, k ≠ j ∧ Sl cx k a) : Arr cx j N f σ :=
  h.fr hF (fun i hi hs => by
    have hZ := cx.Z_eq
    rcases hS _ hs with h' | ⟨k, hk, hsl⟩
    · unfold Cx.ar at h'; omega
    · exact not_Sl_ar cx (by omega) (fun e => hk e.symm) hsl)

set_option maxHeartbeats 2000000 in
theorem main_ht (cx : Cx) (Δ' C D : ℕ) (hRm : Room cx C D) (hΔ : Δ' < 2 ^ cx.W)
    (Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ)
    (hZ : ∀ t0 < pre cx Δ' (dB cx Δ' C D) (CS cx Δ' (dB cx Δ' C D) 2).card, ∀ p < NE cx.I, IsFirst cx.I p →
      ZTab cx Δ' (dB cx Δ' C D) (dxN cx Δ' (dB cx Δ' C D) t0 p) (sxN cx Δ' (dB cx Δ' C D) t0 p) (Z t0 p))
    (hbW : TB0 cx Δ' (dB cx Δ' C D) (pre cx Δ' (dB cx Δ' C D) (CS cx Δ' (dB cx Δ' C D) 2).card) < 2 ^ cx.W)
    (σ0 : ℕ → ℤ) (hpre : PreS (encList cx.I) σ0) :
    SHT cx.W (MAIN Δ' C D) (· = σ0)
      (PostS cx.W [if ∃ t < pre cx Δ' (dB cx Δ' C D) (CS cx Δ' (dB cx Δ' C D) 2).card,
        condf cx Δ' (dB cx Δ' C D) Z t then 1 else 0]) (MAINc cx Δ' C D) := by
  set d := dB cx Δ' C D with hd
  have hRA := hRm.roomA; have hR := hRA; unfold RoomA at hR
  have hZe := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hW1 : 1 < 2 ^ cx.W := by omega
  simp only [MAIN, St.seqs]

  refine SHT.seq (parse_ht cx hRA σ0 hpre) ?_
  refine SHT.pin ?_; rintro σ1 ⟨⟨hB1, hfr1, _, h23, hPA, _⟩, _⟩
  have hK1 : KP cx σ1 := by
    refine ⟨by rw [NE_eq]; exact hPA, by rw [h23, NE_eq], fun a ha => ?_⟩
    rw [hfr1 a (fun h => by unfold PX Cx.ar at h; omega) (by omega) (by omega)]
    obtain ⟨_, _, _, _, h0⟩ := hpre
    have e1 : inBase (encList cx.I).length = cx.iB := rfl
    have e2 : (encList cx.I).length = cx.L := rfl
    exact h0 a (by rw [e1, e2]; have := cx.iB_eq; omega)
  have hcol1 : Arr cx 12 (NE cx.I) (fun e => (val cx.I e : ℤ)) σ1 := hK1.1.col

  refine SHT.seq (first_ht cx hRA σ1 hB1 hK1.2.1 hcol1) ?_
  refine SHT.pin ?_; rintro σ2 ⟨hF2, hfst2⟩
  have cF : ∀ a, SFst cx a → a < 64 ∨ ∃ k, k = 13 ∧ Sl cx k a := fun a ha => by
    unfold SFst at ha; rcases ha with h | h | h | h
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨13, rfl, h⟩
  have hB2 := hF2.base hB1 (fun a ha => by unfold SFst at ha; rcases ha with h | h | h | h
                                           · unfold Wr; omega
                                           · unfold Wr; omega
                                           · unfold Wr; omega
                                           · exact Sl_wr cx h)
  have hK2 := hK1.fr hF2 (fun a ha => by
    unfold SFst at ha; rcases ha with h | h | h | h
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, h⟩)

  refine SHT.seq (deg_ht cx hRA σ2 hB2) ?_
  refine SHT.pin ?_; rintro σ3 ⟨⟨hF3, hdeg3⟩, _⟩
  have cD : ∀ a, SDeg cx a → (35 ≤ a ∧ a < 64) ∨ ∃ k, k = 2 ∧ Sl cx k a := fun a ha => by
    unfold SDeg at ha; rcases ha with h | h
    · left; omega
    · right; exact ⟨2, rfl, h⟩
  have hB3 := hF3.base hB2 (fun a ha => by rcases cD a ha with h | ⟨k, rfl, h⟩
                                           · unfold Wr; omega
                                           · exact Sl_wr cx h)
  have hK3 := hK2.fr hF3 (fun a ha => by
    rcases cD a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨2, le_rfl, by norm_num, by norm_num, by norm_num, h⟩)
  have hfst3 := arr_keep hfst2 (by omega) hF3 (fun a ha => by
    rcases cD a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨2, by norm_num, h⟩)

  refine SHT.seq (gind_ht cx Δ' hRA hΔ σ3 hB3 hdeg3) ?_
  refine SHT.pin ?_; rintro σ4 ⟨⟨hF4, hinS4⟩, _⟩
  have cG : ∀ a, SGI cx a → (35 ≤ a ∧ a < 64) ∨ ∃ k, k = 3 ∧ Sl cx k a := fun a ha => by
    unfold SGI at ha; rcases ha with h | h
    · left; omega
    · right; exact ⟨3, rfl, h⟩
  have hB4 := hF4.base hB3 (fun a ha => by rcases cG a ha with h | ⟨k, rfl, h⟩
                                           · unfold Wr; omega
                                           · exact Sl_wr cx h)
  have hK4 := hK3.fr hF4 (fun a ha => by
    rcases cG a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, h⟩)
  have hfst4 := arr_keep hfst3 (by omega) hF4 (fun a ha => by
    rcases cG a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨3, by norm_num, h⟩)

  refine SHT.seq (degs_ht cx Δ' hRA σ4 hB4 hinS4) ?_
  refine SHT.pin ?_; rintro σ5 ⟨⟨hF5, hdS5⟩, _⟩
  have cS : ∀ a, SDS cx a → (35 ≤ a ∧ a < 64) ∨ ∃ k, k = 4 ∧ Sl cx k a := fun a ha => by
    unfold SDS at ha; rcases ha with h | h
    · left; omega
    · right; exact ⟨4, rfl, h⟩
  have hB5 := hF5.base hB4 (fun a ha => by rcases cS a ha with h | ⟨k, rfl, h⟩
                                           · unfold Wr; omega
                                           · exact Sl_wr cx h)
  have hK5 := hK4.fr hF5 (fun a ha => by
    rcases cS a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, h⟩)
  have hfst5 := arr_keep hfst4 (by omega) hF5 (fun a ha => by
    rcases cS a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨4, by norm_num, h⟩)
  have hinS5 := arr_keep hinS4 hnL hF5 (fun a ha => by
    rcases cS a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨4, by norm_num, h⟩)

  refine SHT.seq (best_ht cx Δ' C D hRm σ5 hB5 hinS5 hdS5) ?_
  refine SHT.pin ?_; rintro σ6 ⟨hF6, h26⟩
  have cB : ∀ a, SBst cx a → (24 ≤ a ∧ a < 64) ∨ ∃ k, k = 6 ∧ Sl cx k a := fun a ha => by
    unfold SBst at ha; rcases ha with h | h | h
    · left; omega
    · left; omega
    · right; exact ⟨6, rfl, h⟩
  have hB6 := hF6.base hB5 (fun a ha => by rcases cB a ha with h | ⟨k, rfl, h⟩
                                           · unfold Wr; omega
                                           · exact Sl_wr cx h)
  have hK6 := hK5.fr hF6 (fun a ha => by
    rcases cB a ha with h | ⟨k, rfl, h⟩
    · left; omega
    · right; exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, h⟩)
  have k6 : ∀ {j N : ℕ} {f : ℕ → ℤ}, j ≠ 6 → N ≤ cx.L → Arr cx j N f σ5 → Arr cx j N f σ6 :=
    fun hj hN h => arr_keep h hN hF6 (fun a ha => by
      rcases cB a ha with h | ⟨k, rfl, h⟩
      · left; omega
      · right; exact ⟨6, fun e => hj e.symm, h⟩)
  have hfst6 := k6 (by norm_num) (by omega) hfst5
  have hinS6 := k6 (by norm_num) hnL hinS5
  have hdS6 := k6 (by norm_num) hnL hdS5

  refine SHT.seq (final_ht cx Δ' d hRA σ6 hB6 (by rw [h26]; rfl) hinS6 hdS6) ?_
  refine SHT.pin ?_; rintro σ7 ⟨hF7, _, hcls7⟩
  have cN : ∀ a, SFin cx a → (35 ≤ a ∧ a < 64) ∨ ∃ k, (k = 6 ∨ k = 5) ∧ Sl cx k a := fun a ha => by
    unfold SFin at ha; rcases ha with h | h | h
    · left; omega
    · right; exact ⟨6, Or.inl rfl, h⟩
    · right; exact ⟨5, Or.inr rfl, h⟩
  have hB7 := hF7.base hB6 (fun a ha => by rcases cN a ha with h | ⟨k, _, h⟩
                                           · unfold Wr; omega
                                           · exact Sl_wr cx h)
  have hK7 := hK6.fr hF7 (fun a ha => by
    rcases cN a ha with h | ⟨k, hk, h⟩
    · left; omega
    · right; exact ⟨k, by omega, by omega, by omega, by omega, h⟩)
  have hfst7 := arr_keep hfst6 (by omega) hF7 (fun a ha => by
    rcases cN a ha with h | ⟨k, hk, h⟩
    · left; omega
    · right; exact ⟨k, by omega, h⟩)

  refine SHT.seq (setup_ht cx Δ' d hRm σ7 hB7 hcls7 hK7.1.sz) ?_
  refine SHT.pin ?_; rintro σ8 ⟨hF8, hSU⟩
  have cT : ∀ a, SSet cx a → (24 ≤ a ∧ a < 64) ∨ ∃ k, (k = 14 ∨ k = 16 ∨ k = 21 ∨ k = 18) ∧ Sl cx k a :=
    fun a ha => by
      unfold SSet at ha; rcases ha with h | h | h | h | h
      · left; omega
      · right; exact ⟨14, by omega, h⟩
      · right; exact ⟨16, by omega, h⟩
      · right; exact ⟨21, by omega, h⟩
      · right; exact ⟨18, by omega, h⟩
  have hB8 := hF8.base hB7 (fun a ha => SSet_wr cx a ha)
  have hK8 := hK7.fr hF8 (fun a ha => by
    rcases cT a ha with h | ⟨k, hk, h⟩
    · left; omega
    · right; exact ⟨k, by omega, by omega, by omega, by omega, h⟩)
  have k8 : ∀ {j N : ℕ} {f : ℕ → ℤ}, j < 14 → N ≤ cx.L → Arr cx j N f σ7 → Arr cx j N f σ8 :=
    fun hj hN h => arr_keep h hN hF8 (fun a ha => by
      rcases cT a ha with h | ⟨k, hk, h⟩
      · left; omega
      · right; exact ⟨k, by omega, h⟩)
  have hG8 : GR cx Δ' d σ8 := ⟨hB8, hK8.2.1, hK8.1.own, hK8.1.col, k8 (by norm_num) (by omega) hfst7,
    k8 (by norm_num) hnL hcls7, hK8.1.off, hK8.1.sz, hSU.l0, hSU.r27, hSU.l1, hSU.r28, hSU.l2, hSU.r29,
    hSU.pw, hSU.r32, hSU.r34, hSU.r30, hSU.r33⟩

  have hTB : TB0 cx Δ' d 0 = cx.Z + 64 * cx.L := by unfold TB0; simp
  refine SHT.seq ((loop_ht cx Δ' d hRm Z hZ hbW).mono (fun σ h => by
    rw [h]; exact ⟨hG8, hSU.r31, fun a ha => hK8.2.2 a (by rw [hTB] at ha; exact ha)⟩) (fun σ h => h) le_rfl) ?_

  refine SHT.pin ?_; rintro σ9 ⟨hG9, h31⟩
  simp only [OUT, St.seqs]
  set ans : ℤ := if ∃ t < pre cx Δ' d (CS cx Δ' d 2).card, condf cx Δ' d Z t then 1 else 0 with hans
  let σa := Function.update σ9 60 1
  let σb := Function.update σa 61 ans
  have o1 : SHT cx.W (.asg 60 (.c 1)) (· = σ9) (· = σa) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl; exact ⟨by norm_num, 1, EV.c1 hW1, rfl⟩
  have o2 : SHT cx.W (.asg 61 (.v 31)) (· = σa) (· = σb) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    exact ⟨by norm_num, ans, EV.v (by norm_num) (by simp only [σa]; rw [upd_ne (by norm_num), h31]), rfl⟩
  have o3 : SHT cx.W (.asg 19 (.c 60)) (· = σb) (PostS cx.W [ans]) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    refine ⟨by norm_num, 60, EV.c (by simp; omega), 60, by simp, by simp, by norm_num, by omega, ?_, ?_⟩
    · simp only [σb, σa]; rw [upd_ne (by norm_num), upd_ne (by norm_num), Function.update_self]; simp
    · intro i hi; simp at hi; subst hi
      show Function.update (Function.update σ9 60 1) 61 ans 61 = _
      rw [Function.update_self]; simp
  exact (SHT.seq o1 (SHT.seq o2 o3)).cost_le le_rfl

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

theorem B01_pos_iff {z : ℤ} (h : B01 z) : 1 ≤ z ↔ z = 1 := by rcases h with rfl | rfl <;> simp

theorem B01_nonneg {z : ℤ} (h : B01 z) : 0 ≤ z := by rcases h with rfl | rfl <;> simp

theorem prod_B01_eq_one {s : Finset ℕ} {f : ℕ → ℤ} (h : ∀ i ∈ s, B01 (f i)) :
    ∏ i ∈ s, f i = 1 ↔ ∀ i ∈ s, f i = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have hs : ∀ i ∈ s, B01 (f i) := fun i hi => h i (mem_insert_of_mem hi)
    have h1 := h a (mem_insert_self a s)
    have h2 := B01_prod hs
    rw [forall_mem_insert, ← ih hs]
    rcases h1 with e | e <;> rcases h2 with e' | e' <;> simp [e, e']

theorem sum_B01_pos {s : Finset ℕ} {f : ℕ → ℤ} (h : ∀ i ∈ s, B01 (f i)) :
    1 ≤ ∑ i ∈ s, f i ↔ ∃ i ∈ s, f i = 1 := by
  constructor
  · intro hs; by_contra hc; push_neg at hc
    have : ∑ i ∈ s, f i = 0 := sum_eq_zero fun i hi => by
      rcases h i hi with e | e
      · exact e
      · exact absurd e (hc i hi)
    omega
  · rintro ⟨i, hi, e⟩
    rw [← e]; exact single_le_sum (fun j hj => B01_nonneg (h j hj)) hi

theorem bz_eq_one {a i : ℕ} : bz a i = 1 ↔ a.testBit i = true := by unfold bz; split_ifs <;> simp_all

variable (cx : Cx) (Δ' d : ℕ)

theorem adjZ_eq_one {i j : ℕ} : adjZ cx i j = 1 ↔ adjN cx.I i j := by unfold adjZ; split_ifs <;> simp_all
theorem adjZ_01 (i j : ℕ) : B01 (adjZ cx i j) := B01.ite _
theorem eqZ_01 (a b : ℕ) : B01 (eqZ a b) := B01.ite _
theorem eqZ_eq_one {a b : ℕ} : eqZ a b = 1 ↔ a = b := by unfold eqZ; split_ifs <;> simp_all

theorem adjN_fin {u v : Fin cx.I.n} : adjN cx.I u.val v.val ↔ cx.I.G.Adj u v :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.isLt, v.isLt, h⟩⟩

theorem adjN_symm {i j : ℕ} : adjN cx.I i j ↔ adjN cx.I j i :=
  ⟨fun ⟨hi, hj, h⟩ => ⟨hj, hi, h.symm⟩, fun ⟨hi, hj, h⟩ => ⟨hj, hi, h.symm⟩⟩

noncomputable def FV (c : ℤ) : Finset (Fin cx.I.n) := univ.filter fun v => v.val ∈ CS cx Δ' d c

theorem mem_FV {c : ℤ} {v : Fin cx.I.n} : v ∈ FV cx Δ' d c ↔ v.val ∈ CS cx Δ' d c := by simp [FV]

theorem UN_FV (c : ℤ) : UN (FV cx Δ' d c) = CS cx Δ' d c := by
  ext i; simp only [UN, FV, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hi; exact ⟨⟨i, mem_range.1 (CS_sub cx Δ' d c hi)⟩, hi, rfl⟩

theorem card_FV (c : ℤ) : (FV cx Δ' d c).card = (CS cx Δ' d c).card := by rw [← card_UN, UN_FV]

theorem rk_FV (c : ℤ) (v : Fin cx.I.n) : rk (FV cx Δ' d c) v = posIn (CS cx Δ' d c) v.val := by
  unfold rk; rw [UN_FV]

theorem mem_loc_FV {c : ℤ} {B : Finset ℕ} {v : Fin cx.I.n} :
    v ∈ loc (FV cx Δ' d c) B ↔ v.val ∈ CS cx Δ' d c ∧ posIn (CS cx Δ' d c) v.val ∈ B := by
  unfold loc; simp [mem_FV, rk_FV]

theorem exists_loc_FV {c : ℤ} {B : Finset ℕ} (hB : B ⊆ range (CS cx Δ' d c).card) (P : ℕ → Prop) :
    (∃ v ∈ loc (FV cx Δ' d c) B, P v.val) ↔ ∃ a ∈ B, P (atIn (CS cx Δ' d c) a) := by
  constructor
  · rintro ⟨v, hv, hP⟩
    rw [mem_loc_FV] at hv
    exact ⟨_, hv.2, by rw [atIn_posIn hv.1]; exact hP⟩
  · rintro ⟨a, ha, hP⟩
    have ha' := mem_range.1 (hB ha)
    refine ⟨⟨atIn (CS cx Δ' d c) a, atIn_lt cx Δ' d c ha'⟩, (mem_loc_FV cx Δ' d).2 ⟨(atIn_spec ha').1, ?_⟩, hP⟩
    rw [(atIn_spec ha').2]; exact ha

theorem forall_loc_FV {c : ℤ} {B : Finset ℕ} (hB : B ⊆ range (CS cx Δ' d c).card) (P : ℕ → Prop) :
    (∀ v ∈ loc (FV cx Δ' d c) B, P v.val) ↔ ∀ a ∈ B, P (atIn (CS cx Δ' d c) a) := by
  have := exists_loc_FV cx Δ' d hB (fun v => ¬ P v)
  constructor
  · intro h a ha; by_contra hc; obtain ⟨v, hv, hn⟩ := this.2 ⟨a, ha, hc⟩; exact hn (h v hv)
  · intro h v hv; by_contra hc; obtain ⟨a, ha, hn⟩ := this.1 ⟨v, hv, hc⟩; exact hn (h a ha)

theorem loc_FV_range (c : ℤ) : loc (FV cx Δ' d c) (range (CS cx Δ' d c).card) = FV cx Δ' d c := by
  ext v; rw [mem_loc_FV, mem_FV]; constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, mem_range.2 (posIn_lt h)⟩

theorem exists_FV {c : ℤ} (P : ℕ → Prop) :
    (∃ v ∈ FV cx Δ' d c, P v.val) ↔ ∃ a < (CS cx Δ' d c).card, P (atIn (CS cx Δ' d c) a) := by
  rw [← loc_FV_range, exists_loc_FV cx Δ' d (subset_refl _)]; simp

theorem loc_FV_sub_iff {c : ℤ} {B B' : Finset ℕ} (hB : B ⊆ range (CS cx Δ' d c).card)
    (hB' : B' ⊆ range (CS cx Δ' d c).card) : loc (FV cx Δ' d c) B ⊆ loc (FV cx Δ' d c) B' ↔ B ⊆ B' := by
  constructor
  · intro h
    have h1 := image_subset_image (f := rk (FV cx Δ' d c)) h
    rwa [image_loc (by rw [card_FV]; exact hB), image_loc (by rw [card_FV]; exact hB')] at h1
  · exact loc_mono

noncomputable def pcol (t : ℕ) (v : Fin cx.I.n) : ℕ := czf cx Δ' d t (posIn (CS cx Δ' d 2) v.val)

noncomputable def Lr (t : ℕ) : Fin cx.I.n → Finset ℕ := resL cx.I.G cx.I.L (FV cx Δ' d 2) (pcol cx Δ' d t)

theorem mem_Lr (t : ℕ) (u : Fin cx.I.n) (j : ℕ) :
    j ∈ Lr cx Δ' d t u ↔ j ∈ cx.I.L u ∧
      ∀ i < (CS cx Δ' d 2).card, ¬ (adjN cx.I (v0L cx Δ' d i) u.val ∧ czf cx Δ' d t i = j) := by
  unfold Lr resL
  rw [mem_sdiff, mem_image]
  apply and_congr_right; intro _
  have e := exists_FV cx Δ' d (c := 2)
    (fun z => adjN cx.I u.val z ∧ czf cx Δ' d t (posIn (CS cx Δ' d 2) z) = j)
  constructor
  · intro h i hi ⟨ha, hc⟩
    apply h
    obtain ⟨z, hz, hP⟩ := e.2 ⟨i, hi, by
      rw [(atIn_spec hi).2, adjN_symm]; exact ⟨ha, hc⟩⟩
    exact ⟨z, mem_filter.2 ⟨hz, (adjN_fin cx).1 hP.1⟩, hP.2⟩
  · rintro h ⟨z, hz, hc⟩
    rw [mem_filter] at hz
    obtain ⟨i, hi, hP⟩ := e.1 ⟨z, hz.1, (adjN_fin cx).2 hz.2, hc⟩
    rw [(atIn_spec hi).2, adjN_symm] at hP
    exact h i hi hP

theorem rff_eq (t e : ℕ) (he : e < NE cx.I) :
    rff cx Δ' d t e = if val cx.I e ∈ Lr cx Δ' d t ⟨own cx.I e, own_lt cx.I e he⟩ then 1 else 0 := by
  have h01 := rff_01 cx Δ' d t e
  have hL : val cx.I e ∈ cx.I.L ⟨own cx.I e, own_lt cx.I e he⟩ := by
    have := val_mem cx.I e he; rwa [LN_lt cx.I _ (own_lt cx.I e he)] at this
  have key : rff cx Δ' d t e = 1 ↔ val cx.I e ∈ Lr cx Δ' d t ⟨own cx.I e, own_lt cx.I e he⟩ := by
    rw [mem_Lr]; simp only [hL, true_and]
    unfold rff; rw [prod_B01_eq_one (fun i _ => rgf_01 cx Δ' d t e i)]
    apply forall_congr'; intro i; simp only [mem_range]
    apply imp_congr_right; intro _
    unfold rgf
    rcases adjZ_01 cx (v0L cx Δ' d i) (own cx.I e) with h1 | h1 <;>
      rcases eqZ_01 (czf cx Δ' d t i) (val cx.I e) with h2 | h2
    all_goals
      have e1 := (adjZ_eq_one cx (i := v0L cx Δ' d i) (j := own cx.I e))
      have e2 := (eqZ_eq_one (a := czf cx Δ' d t i) (b := val cx.I e))
      simp only [h1, h2] at e1 e2 ⊢
      norm_num at e1 e2 ⊢
      tauto
  split_ifs with h
  · exact key.2 h
  · rcases h01 with h0 | h0
    · exact h0
    · exact absurd (key.1 h0) h

theorem hasc_pos (t u p : ℕ) (hu : u < cx.I.n) (hp : p < NE cx.I) :
    1 ≤ hasc cx Δ' d t u p ↔ val cx.I p ∈ Lr cx Δ' d t ⟨u, hu⟩ := by
  unfold hasc
  rw [sum_B01_pos (fun e he => ((eqZ_01 _ _).mul (eqZ_01 _ _)).mul (rff_01 cx Δ' d t e))]
  constructor
  · rintro ⟨e, he, h⟩
    have he' := mem_range.1 he
    have h3 : eqZ (own cx.I e) u * eqZ (val cx.I e) (val cx.I p) = 1 ∧ rff cx Δ' d t e = 1 := by
      rcases ((eqZ_01 (own cx.I e) u).mul (eqZ_01 (val cx.I e) (val cx.I p))) with a | a <;>
        rcases rff_01 cx Δ' d t e with b | b <;> simp_all
    have h4 : eqZ (own cx.I e) u = 1 ∧ eqZ (val cx.I e) (val cx.I p) = 1 := by
      rcases eqZ_01 (own cx.I e) u with a | a <;> rcases eqZ_01 (val cx.I e) (val cx.I p) with b | b <;>
        simp_all
    simp only [eqZ_eq_one] at h4
    have hr := h3.2; rw [rff_eq cx Δ' d t e he'] at hr
    split_ifs at hr with hm
    · obtain ⟨ho, hv⟩ := h4
      have : (⟨own cx.I e, own_lt cx.I e he'⟩ : Fin cx.I.n) = ⟨u, hu⟩ := Fin.ext ho
      rw [this, hv] at hm; exact hm
    · simp at hr
  · intro h
    have hL : val cx.I p ∈ LN cx.I u := by
      rw [LN_lt cx.I u hu]; unfold Lr resL at h; exact (mem_sdiff.1 h).1
    obtain ⟨e, he, hv, ho⟩ := exists_idx cx.I _ _ hL
    refine ⟨e, mem_range.2 he, ?_⟩
    rw [rff_eq cx Δ' d t e he]
    have : (⟨own cx.I e, own_lt cx.I e he⟩ : Fin cx.I.n) = ⟨u, hu⟩ := Fin.ext ho
    rw [this, hv, if_pos h]; simp [eqZ, ho]

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

theorem bits_sub_two_pow {x k : ℕ} (h : x.testBit k = true) : bits (x - 2 ^ k) = (bits x).erase k := by
  have hk : k ∈ bits x := mem_bits.2 h
  have e : x - 2 ^ k = ∑ i ∈ (bits x).erase k, 2 ^ i := by
    have := add_sum_erase (bits x) (fun i => 2 ^ i) hk
    rw [sum_bits] at this; omega
  rw [e, KColoringFaster.ZB.bits_sum]

theorem bits_filter_sum (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    bits (∑ i ∈ range k, if P i then 2 ^ i else 0) = (range k).filter P := by
  have e : (∑ i ∈ range k, if P i then 2 ^ i else 0) = ∑ i ∈ (range k).filter P, 2 ^ i :=
    (Finset.sum_filter (s := range k) (p := P) (f := fun i => 2 ^ i)).symm
  rw [e]; exact KColoringFaster.ZB.bits_sum _

variable (cx : Cx) (Δ' d : ℕ)

theorem bits_mskN (t : ℕ) (S : Finset ℕ) (p k : ℕ) :
    bits (mskN cx Δ' d t S p k) = (range k).filter (fun i => 1 ≤ hasc cx Δ' d t (atIn S i) p) := by
  unfold mskN; exact bits_filter_sum k _

theorem bits_lt_sub {x m : ℕ} (hx : x < 2 ^ m) : bits x ⊆ range m := bits_subset_range hx

noncomputable def Zf (DX : ℕ) (k t x : ℕ) : ℤ :=
  Zk cx.I.G (FV cx Δ' d 0) (loc (FV cx Δ' d 0) (bits DX)) (loc (FV cx Δ' d 1) (bits t)) k (bits x)

theorem g0a_eq {x DX : ℕ} (hx : x < 2 ^ (CS cx Δ' d 0).card) :
    g0a x DX (CS cx Δ' d 0).card = if bits x ⊆ bits DX then 1 else 0 := by
  have h01 := g0a_01 x DX (CS cx Δ' d 0).card
  have key : g0a x DX (CS cx Δ' d 0).card = 1 ↔ bits x ⊆ bits DX := by
    unfold g0a
    rw [prod_B01_eq_one (fun i _ => ((bz_01 x i).mul (bz_01 DX i).one_sub).one_sub)]
    constructor
    · intro h i hi
      have hi' := mem_range.1 (bits_subset_range hx hi)
      have := h i (mem_range.2 hi')
      rw [mem_bits] at hi ⊢
      have e1 : bz x i = 1 := bz_eq_one.2 hi
      rw [e1] at this
      by_contra hc
      have : bz DX i = 0 := by unfold bz; simp [hc]
      simp_all
    · intro h i _
      rcases bz_01 x i with e | e
      · rw [e]; ring
      · have := h (mem_bits.2 (bz_eq_one.1 e))
        rw [mem_bits] at this; rw [e, bz_eq_one.2 this]; ring
  split_ifs with h
  · exact key.2 h
  · rcases h01 with h0 | h0
    · exact h0
    · exact absurd (key.1 h0) h

theorem one_sub_mul3 {a b c : ℤ} (ha : B01 a) (hb : B01 b) (hc : B01 c) :
    1 - a * b * c = 1 ↔ ¬ (a = 1 ∧ b = 1 ∧ c = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

theorem indep_loc_iff {x : ℕ} (hx : x < 2 ^ (CS cx Δ' d 0).card) :
    IndepSet cx.I.G (loc (FV cx Δ' d 0) (bits x)) ↔
      ∀ a ∈ bits x, ∀ b ∈ bits x, ¬ adjN cx.I (uL cx Δ' d a) (uL cx Δ' d b) := by
  have hB := bits_subset_range hx
  unfold IndepSet
  simp only [← adjN_fin cx]
  rw [forall_loc_FV cx Δ' d hB (fun u => ∀ v ∈ loc (FV cx Δ' d 0) (bits x), ¬ adjN cx.I u v.val)]
  apply forall₂_congr; intro a _
  exact forall_loc_FV cx Δ' d hB (fun v => ¬ adjN cx.I (atIn (CS cx Δ' d 0) a) v)

theorem g0r_prod {x : ℕ} (hx : x < 2 ^ (CS cx Δ' d 0).card) :
    ∏ a ∈ range (CS cx Δ' d 0).card, g0r cx Δ' d x a (CS cx Δ' d 0).card =
      if IndepSet cx.I.G (loc (FV cx Δ' d 0) (bits x)) then 1 else 0 := by
  have hB := bits_subset_range hx
  have h01 : ∀ a ∈ range (CS cx Δ' d 0).card, B01 (g0r cx Δ' d x a (CS cx Δ' d 0).card) := fun a _ =>
    g0r_01 cx Δ' d x a _
  have key : ∏ a ∈ range (CS cx Δ' d 0).card, g0r cx Δ' d x a (CS cx Δ' d 0).card = 1 ↔
      IndepSet cx.I.G (loc (FV cx Δ' d 0) (bits x)) := by
    rw [prod_B01_eq_one h01, indep_loc_iff cx Δ' d hx]
    have hf : ∀ a b, B01 (1 - bz x a * bz x b * adjZ cx (uL cx Δ' d a) (uL cx Δ' d b)) := fun a b =>
      (((bz_01 x a).mul (bz_01 x b)).mul (adjZ_01 cx _ _)).one_sub
    constructor
    · intro h a ha b hb hadj
      have h1 := h a (mem_range.2 (mem_range.1 (hB ha)))
      unfold g0r at h1; rw [prod_B01_eq_one (fun b _ => hf a b)] at h1
      have h2 := h1 b (mem_range.2 (mem_range.1 (hB hb)))
      rw [one_sub_mul3 (bz_01 x a) (bz_01 x b) (adjZ_01 cx _ _)] at h2
      exact h2 ⟨bz_eq_one.2 (mem_bits.1 ha), bz_eq_one.2 (mem_bits.1 hb), (adjZ_eq_one cx).2 hadj⟩
    · intro h a _
      unfold g0r; rw [prod_B01_eq_one (fun b _ => hf a b)]
      intro b _
      rw [one_sub_mul3 (bz_01 x a) (bz_01 x b) (adjZ_01 cx _ _)]
      rintro ⟨e1, e2, e3⟩
      exact h a (mem_bits.2 (bz_eq_one.1 e1)) b (mem_bits.2 (bz_eq_one.1 e2)) ((adjZ_eq_one cx).1 e3)
  split_ifs with h
  · exact key.2 h
  · rcases B01_prod h01 with h0 | h0
    · exact h0
    · exact absurd (key.1 h0) h

theorem tcnt_pos {x i : ℕ} (hx : x < 2 ^ (CS cx Δ' d 0).card) :
    1 ≤ tcnt cx Δ' d x i ↔ ∃ a ∈ bits x, adjN cx.I (sL cx Δ' d i) (uL cx Δ' d a) := by
  unfold tcnt
  rw [sum_B01_pos (fun u _ => (bz_01 x u).mul (adjZ_01 cx _ _))]
  constructor
  · rintro ⟨a, _, h⟩
    have : bz x a = 1 ∧ adjZ cx (sL cx Δ' d i) (uL cx Δ' d a) = 1 := by
      rcases bz_01 x a with e | e <;> rcases adjZ_01 cx (sL cx Δ' d i) (uL cx Δ' d a) with f | f <;> simp_all
    exact ⟨a, mem_bits.2 (bz_eq_one.1 this.1), (adjZ_eq_one cx).1 this.2⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨a, mem_range.2 (mem_range.1 (bits_subset_range hx ha)), ?_⟩
    rw [bz_eq_one.2 (mem_bits.1 ha), (adjZ_eq_one cx).2 h]; ring

theorem Bset_loc_iff {x t : ℕ} (hx : x < 2 ^ (CS cx Δ' d 0).card) (ht : t < 2 ^ (CS cx Δ' d 1).card) :
    loc (FV cx Δ' d 0) (bits x) ∈ Bset cx.I.G (FV cx Δ' d 0) (loc (FV cx Δ' d 1) (bits t)) ↔
      ∀ i ∈ bits t, 1 ≤ tcnt cx Δ' d x i := by
  unfold Bset
  rw [mem_filter, mem_powerset]
  simp only [loc_sub, true_and]
  have e1 : ∀ s : Fin cx.I.n, (loc (FV cx Δ' d 0) (bits x) ∩ nbr cx.I.G s).Nonempty ↔
      ∃ v ∈ loc (FV cx Δ' d 0) (bits x), adjN cx.I s.val v.val := by
    intro s; constructor
    · rintro ⟨v, hv⟩; rw [mem_inter, nbr, mem_filter] at hv; exact ⟨v, hv.1, (adjN_fin cx).2 hv.2.2⟩
    · rintro ⟨v, hv, h⟩; exact ⟨v, mem_inter.2 ⟨hv, by rw [nbr, mem_filter]; exact ⟨mem_univ _, (adjN_fin cx).1 h⟩⟩⟩
  simp only [e1]
  rw [forall_loc_FV cx Δ' d (bits_subset_range ht) (fun s => ∃ v ∈ loc (FV cx Δ' d 0) (bits x), adjN cx.I s v.val)]
  apply forall₂_congr; intro i _
  rw [tcnt_pos cx Δ' d hx, exists_loc_FV cx Δ' d (bits_subset_range hx)]; rfl

theorem Zk_bnd {n : ℕ} (G : SimpleGraph (Fin n)) (U D T : Finset (Fin n)) (k : ℕ) (X : Finset ℕ) :
    0 ≤ Zk G U D T k X ∧ Zk G U D T k X ≤ 2 ^ k := by
  unfold Zk
  have hg : ∀ Y, B01 (gz G U D T Y) := fun Y => by unfold gz; exact B01.ite _
  refine ⟨sum_nonneg fun Y _ => B01_nonneg (hg _), ?_⟩
  calc _ ≤ ∑ Y ∈ (X ∩ range k).powerset, (1 : ℤ) := sum_le_sum fun Y _ => by
          rcases hg (Y ∪ (X \ range k)) with e | e <;> rw [e] <;> norm_num
    _ = ((2 : ℕ) ^ (X ∩ range k).card : ℕ) := by
          rw [sum_const, card_powerset, nsmul_eq_mul, mul_one]
    _ ≤ ((2 : ℕ) ^ k : ℕ) := by
          have : (X ∩ range k).card ≤ k := by
            have := card_le_card (inter_subset_right (s₁ := X) (s₂ := range k)); simpa using this
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
    _ = 2 ^ k := by push_cast; ring

theorem ztab_Zf (DX SX : ℕ) (hDX : DX < 2 ^ (CS cx Δ' d 0).card) :
    ZTab cx Δ' d DX SX (Zf cx Δ' d DX) := by
  have hDXB := bits_subset_range hDX
  have hm := card_FV cx Δ' d 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx hT
    unfold Zf; rw [Zk_zero]; unfold gz g0f
    rw [g0a_eq cx Δ' d hx, g0r_prod cx Δ' d hx]
    have hB : loc (FV cx Δ' d 0) (bits x) ∈ Bset cx.I.G (FV cx Δ' d 0) (loc (FV cx Δ' d 1) (bits t)) := by
      rw [Bset_loc_iff cx Δ' d hx ht]; intro i hi; exact (mem_filter.1 (hT hi)).2.2
    simp only [loc_FV_sub_iff cx Δ' d (bits_subset_range hx) hDXB]
    by_cases h1 : bits x ⊆ bits DX <;> by_cases h2 : IndepSet cx.I.G (loc (FV cx Δ' d 0) (bits x)) <;>
      simp [h1, h2, hB]
  · intro k _ t ht x hx hS hT
    unfold Zf; apply Zk_eq_zero
    rw [Bset_loc_iff cx Δ' d hx ht]
    intro h; apply hT
    intro i hi
    refine mem_filter.2 ⟨mem_range.2 (mem_range.1 (bits_subset_range ht hi)), mem_bits.1 (hS hi), h i hi⟩
  · intro k _ t _ x _ hk
    unfold Zf
    rw [Zk_succ_mem _ _ _ _ k _ (mem_bits.2 hk), bits_sub_two_pow hk]
  · intro k _ t _ x _ hk
    unfold Zf
    exact Zk_succ_not_mem _ _ _ _ k _ (fun h => hk (mem_bits.1 h))
  · intro k _ t _ x _
    exact Zk_bnd _ _ _ _ k _

noncomputable def ZZ (t0 p : ℕ) : ℕ → ℕ → ℕ → ℤ := Zf cx Δ' d (dxN cx Δ' d t0 p)

theorem ztab_ZZ (t0 p : ℕ) : ZTab cx Δ' d (dxN cx Δ' d t0 p) (sxN cx Δ' d t0 p) (ZZ cx Δ' d t0 p) :=
  ztab_Zf cx Δ' d _ _ (mskN_lt cx Δ' d _ _ _ _)

theorem loc_dxN (t0 p : ℕ) (hp : p < NE cx.I) :
    loc (FV cx Δ' d 0) (bits (dxN cx Δ' d t0 p)) = Dset (Lr cx Δ' d t0) (FV cx Δ' d 0) (val cx.I p) := by
  ext v
  rw [mem_loc_FV, Dset, mem_filter, mem_FV]
  unfold dxN; rw [bits_mskN, mem_filter, mem_range]
  constructor
  · rintro ⟨h0, -, h1⟩
    rw [atIn_posIn h0, hasc_pos cx Δ' d t0 v.val p v.isLt hp] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, posIn_lt h0, ?_⟩
    rw [atIn_posIn h0, hasc_pos cx Δ' d t0 v.val p v.isLt hp]; exact h1

theorem loc_sxN (t0 p : ℕ) (hp : p < NE cx.I) :
    loc (FV cx Δ' d 1) (bits (sxN cx Δ' d t0 p)) = Sj (Lr cx Δ' d t0) (FV cx Δ' d 1) (val cx.I p) := by
  ext v
  rw [mem_loc_FV, Sj, mem_filter, mem_FV]
  unfold sxN; rw [bits_mskN, mem_filter, mem_range]
  constructor
  · rintro ⟨h0, -, h1⟩
    rw [atIn_posIn h0, hasc_pos cx Δ' d t0 v.val p v.isLt hp] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, posIn_lt h0, ?_⟩
    rw [atIn_posIn h0, hasc_pos cx Δ' d t0 v.val p v.isLt hp]; exact h1

theorem Tvf_ZZ (t0 p t x : ℕ) (hp : p < NE cx.I) (hf : IsFirst cx.I p) (ht : t < 2 ^ (CS cx Δ' d 1).card)
    (hx : x < 2 ^ (CS cx Δ' d 0).card) (hS : bits t ⊆ bits (sxN cx Δ' d t0 p)) :
    Tvf cx Δ' d (ZZ cx Δ' d) t0 p t x =
      (beta cx.I.G (Lr cx Δ' d t0) (FV cx Δ' d 0) (val cx.I p) (loc (FV cx Δ' d 0) (bits x))
        (loc (FV cx Δ' d 1) (bits t)) : ℤ) := by
  unfold Tvf; rw [if_pos ⟨hp, hf, ht, hx, hS⟩]
  unfold ZZ Zf; rw [loc_dxN cx Δ' d t0 p hp, ← card_FV cx Δ' d 0]
  exact Zk_final _ _ _ _ _ _ (by rw [card_FV]; exact bits_subset_range hx)

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

theorem popN_eq {τ k : ℕ} (hτ : τ < 2 ^ k) : popN τ k = ((bits τ).card : ℤ) := by
  unfold popN
  have hB := bits_subset_range hτ
  have e : ∀ i ∈ range k, bz τ i = if i ∈ bits τ then 1 else 0 := fun i _ => by
    unfold bz; simp only [mem_bits]
  rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.2 hB]; simp

theorem sign_eq (a : ℕ) : (1 - 2 * ((a : ℤ) % 2)) = (-1 : ℤ) ^ a := by
  rcases Nat.even_or_odd a with h | h
  · rw [h.neg_one_pow]
    have : (a : ℤ) % 2 = 0 := by obtain ⟨r, rfl⟩ := h; push_cast; omega
    rw [this]; ring
  · rw [h.neg_one_pow]
    have : (a : ℤ) % 2 = 1 := by obtain ⟨r, rfl⟩ := h; push_cast; omega
    rw [this]; ring

theorem card_bits_encN (S : Finset ℕ) {τ : ℕ} (hτ : τ < 2 ^ S.card) : (bits (encN S τ)).card = (bits τ).card := by
  rw [bits_encN S hτ, card_image_of_injOn]
  intro i hi j hj h
  exact atIn_inj' S (mem_range.1 (bits_subset_range hτ hi)) (mem_range.1 (bits_subset_range hτ hj)) h

theorem sum_encN {β : Type*} [AddCommMonoid β] (S : Finset ℕ) (F : Finset ℕ → β) :
    ∑ τ ∈ range (2 ^ S.card), F (bits (encN S τ)) = ∑ B ∈ S.powerset, F B := by
  apply sum_nbij (fun τ => bits (encN S τ))
  · intro τ hτ; exact mem_powerset.2 (bits_encN_sub S (mem_range.1 hτ))
  · intro τ1 h1 τ2 h2 h
    apply encN_inj S (mem_range.1 h1) (mem_range.1 h2)
    simp only at h
    rw [← KColoringFaster.ZB.sum_bits (encN S τ1), ← KColoringFaster.ZB.sum_bits (encN S τ2), h]
  · intro B hB
    have hB' := mem_powerset.1 hB
    obtain ⟨τ, hτ, e⟩ := encN_surj S (t := ∑ i ∈ B, 2 ^ i) (by rw [KColoringFaster.ZB.bits_sum]; exact hB')
    exact ⟨τ, mem_range.2 hτ, by simp only; rw [e, KColoringFaster.ZB.bits_sum]⟩
  · intro τ _; rfl

theorem sum_loc_powerset {n : ℕ} {β : Type*} [AddCommMonoid β] (U : Finset (Fin n)) (B0 : Finset ℕ)
    (hB0 : B0 ⊆ range U.card) (F : Finset (Fin n) → β) :
    ∑ B ∈ B0.powerset, F (loc U B) = ∑ T ∈ (loc U B0).powerset, F T := by
  apply sum_nbij' (fun B => loc U B) (fun T => T.image (rk U))
  · intro B hB; exact mem_powerset.2 (loc_mono (mem_powerset.1 hB))
  · intro T hT
    have := image_subset_image (f := rk U) (mem_powerset.1 hT)
    rw [image_loc hB0] at this; exact mem_powerset.2 this
  · intro B hB; exact image_loc ((mem_powerset.1 hB).trans hB0)
  · intro T hT; exact loc_image ((mem_powerset.1 hT).trans (loc_sub _ _))
  · intro B _; rfl

theorem loc_inter {n : ℕ} (U : Finset (Fin n)) (B B' : Finset ℕ) : loc U (B ∩ B') = loc U B ∩ loc U B' := by
  ext v; simp [loc, mem_filter, mem_inter]; tauto

theorem bits_tmN (S : Finset ℕ) (F : ℕ) {τ : ℕ} (hτ : τ < 2 ^ S.card) :
    bits (tmN τ F (atIn S) S.card) = bits (encN S τ) ∩ bits F := by
  have hinj : ∀ i ∈ range S.card, ∀ j ∈ range S.card, atIn S i = atIn S j → i = j := fun i hi j hj h =>
    atIn_inj' S (mem_range.1 hi) (mem_range.1 hj) h
  have e : tmN τ F (atIn S) S.card = ∑ t ∈ ((range S.card).filter
      (fun i => τ.testBit i = true ∧ F.testBit (atIn S i) = true)).image (atIn S), 2 ^ t := by
    unfold tmN; rw [sum_image (fun i hi j hj h => hinj i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 h),
      sum_filter]
  rw [e, KColoringFaster.ZB.bits_sum, bits_encN S hτ]
  ext t; simp only [mem_image, mem_filter, mem_range, mem_inter, mem_bits]
  constructor
  · rintro ⟨i, ⟨hi, h1, h2⟩, rfl⟩; exact ⟨⟨i, h1, rfl⟩, h2⟩
  · rintro ⟨⟨i, h1, rfl⟩, h2⟩
    exact ⟨i, ⟨mem_range.1 (bits_subset_range hτ (mem_bits.2 h1)), h1, h2⟩, rfl⟩

variable (cx : Cx) (Δ' d : ℕ)

theorem TLset_full_sub (x : ℕ) : TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1) ⊆ range (CS cx Δ' d 1).card :=
  TLset_sub cx Δ' d _ _

theorem loc_TLset_full {x : ℕ} (hx : x < 2 ^ (CS cx Δ' d 0).card) :
    loc (FV cx Δ' d 1) (TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)) =
      TS cx.I.G (FV cx Δ' d 1) (loc (FV cx Δ' d 0) (bits x)) := by
  ext s
  rw [mem_loc_FV, TS, mem_filter, mem_FV]
  apply and_congr_right; intro hs
  unfold TLset; rw [mem_filter, mem_range]
  have hlt := posIn_lt hs
  have hM : (2 ^ (CS cx Δ' d 1).card - 1).testBit (posIn (CS cx Δ' d 1) s.val) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hlt
  rw [tcnt_pos cx Δ' d hx]
  simp only [hlt, hM, true_and]
  have e1 : (loc (FV cx Δ' d 0) (bits x) ∩ nbr cx.I.G s).Nonempty ↔
      ∃ v ∈ loc (FV cx Δ' d 0) (bits x), adjN cx.I s.val v.val := by
    constructor
    · rintro ⟨v, hv⟩; rw [mem_inter, nbr, mem_filter] at hv; exact ⟨v, hv.1, (adjN_fin cx).2 hv.2.2⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, mem_inter.2 ⟨hv, by rw [nbr, mem_filter]; exact ⟨mem_univ _, (adjN_fin cx).1 h⟩⟩⟩
  rw [e1, exists_loc_FV cx Δ' d (bits_subset_range hx) (fun v => adjN cx.I s.val v)]
  unfold sL uL; rw [atIn_posIn hs]

noncomputable def Pal : Finset ℕ := ((range (NE cx.I)).filter (IsFirst cx.I)).image (val cx.I)

theorem prod_first (f : ℕ → ℤ) :
    ∏ p ∈ range (NE cx.I), (if IsFirst cx.I p then f (val cx.I p) else 1) = ∏ j ∈ Pal cx, f j := by
  rw [← prod_filter, Pal, prod_image]
  intro i hi j hj h
  exact first_unique cx.I i j (mem_filter.1 hi).2 (mem_filter.1 hj).2 h

theorem palA_sub (t0 : ℕ) (A : Finset (Fin cx.I.n)) : palA (Lr cx Δ' d t0) A ⊆ Pal cx := by
  intro j hj
  obtain ⟨u, _, hu⟩ := mem_biUnion.1 hj
  have hL : j ∈ LN cx.I u.val := by
    rw [LN_lt cx.I u.val u.isLt]; unfold Lr resL at hu; exact (mem_sdiff.1 hu).1
  obtain ⟨e, he, hv, _⟩ := exists_idx cx.I _ _ hL
  obtain ⟨p, hp, hf, hpv⟩ := exists_first cx.I j ⟨e, he, hv⟩
  exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_range.2 hp, hf⟩, hpv⟩

theorem FV_disj01 : Disjoint (FV cx Δ' d 0) (FV cx Δ' d 1) := by
  rw [disjoint_left]; intro v h0 h1
  rw [mem_FV] at h0 h1; unfold CS at h0 h1; rw [mem_filter] at h0 h1
  rw [h0.2] at h1; norm_num at h1

noncomputable def AV : Finset (Fin cx.I.n) := FV cx Δ' d 0 ∪ FV cx Δ' d 1

theorem AV_sdiff : AV cx Δ' d \ FV cx Δ' d 1 = FV cx Δ' d 0 := by
  unfold AV; rw [union_sdiff_right, sdiff_eq_left.2 (FV_disj01 cx Δ' d)]

set_option maxHeartbeats 1000000 in
theorem Hs_eq (t0 : ℕ) :
    Hs cx Δ' d (Tvf cx Δ' d (ZZ cx Δ' d) t0) (sxN cx Δ' d t0) =
      Hsw cx.I.G (Lr cx Δ' d t0) (Pal cx) (AV cx Δ' d) (FV cx Δ' d 1) := by
  set U := FV cx Δ' d 0 with hU
  set S := FV cx Δ' d 1 with hS
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  have hUc : U.card = m := card_FV cx Δ' d 0
  unfold Hs Hsw
  rw [AV_sdiff, ← hU]
  rw [show (2 : ℕ) ^ m = 2 ^ U.card by rw [hUc]]
  rw [← sum_loc U (fun V => (-1 : ℤ) ^ (U.card - V.card) * ∑ T ∈ (TS cx.I.G S V).powerset, (-1 : ℤ) ^ T.card *
      ∏ j ∈ Pal cx, (beta cx.I.G (Lr cx Δ' d t0) U j V (T ∩ Sj (Lr cx Δ' d t0) S j) : ℤ))]
  apply sum_congr rfl; intro x hx
  have hx' : x < 2 ^ m := by rw [← hUc]; exact mem_range.1 hx
  have hXB := bits_subset_range hx'
  set V := loc U (bits x) with hV
  have hVc : V.card = (bits x).card := by rw [hV, card_loc (by rw [hUc]; exact hXB)]
  set TL := TLset cx Δ' d x (2 ^ q - 1) with hTL
  have hTLs : TL ⊆ range q := TLset_full_sub cx Δ' d x
  have hTLS : loc S TL = TS cx.I.G S V := loc_TLset_full cx Δ' d hx'
  unfold innerf
  rw [← hTL, ← hTLS, mul_sum]
  rw [← sum_loc_powerset S TL (by rw [card_FV]; exact hTLs)]
  rw [← sum_encN TL]
  apply sum_congr rfl; intro τ hτ
  have hτ' : τ < 2 ^ TL.card := mem_range.1 hτ
  have hEB := bits_encN_sub TL hτ'
  have hcard : (loc S (bits (encN TL τ))).card = (bits τ).card := by
    rw [card_loc (by rw [card_FV]; exact hEB.trans hTLs), card_bits_encN TL hτ']
  unfold termf
  rw [popN_eq hτ', popN_eq hx', hcard]
  have hsg : (1 - 2 * (((m : ℤ) - ((bits x).card : ℤ) + ((bits τ).card : ℤ)) % 2)) =
      (-1 : ℤ) ^ (U.card - V.card) * (-1 : ℤ) ^ (bits τ).card := by
    have hle : (bits x).card ≤ m := by
      have := card_le_card hXB; simpa using this
    rw [← pow_add, ← sign_eq, hVc, hUc]; congr 2; push_cast [Nat.cast_sub hle]; ring
  rw [hsg, mul_assoc]
  congr 2
  unfold pf
  rw [← prod_first cx]
  apply prod_congr rfl; intro p hp
  have hp' := mem_range.1 hp
  split_ifs with hf
  · have hlt : tmN τ (sxN cx Δ' d t0 p) (atIn TL) TL.card < 2 ^ q := by
      have hb : bits (tmN τ (sxN cx Δ' d t0 p) (atIn TL) TL.card) ⊆ range q := by
        rw [bits_tmN TL _ hτ']; exact inter_subset_left.trans (hEB.trans hTLs)
      have := KColoringFaster.ZB.sum_bits (tmN τ (sxN cx Δ' d t0 p) (atIn TL) TL.card)
      rw [← this]; exact Nat.geomSum_lt le_rfl (fun i hi => mem_range.1 (hb hi))
    rw [Tvf_ZZ cx Δ' d t0 p _ x hp' hf hlt hx' (by rw [bits_tmN TL _ hτ']; exact inter_subset_right)]
    rw [bits_tmN TL _ hτ', loc_inter, loc_sxN cx Δ' d t0 p hp']
  · rfl

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

variable (cx : Cx) (Δ' d : ℕ)

theorem forall_FV {c : ℤ} (P : ℕ → Prop) :
    (∀ v ∈ FV cx Δ' d c, P v.val) ↔ ∀ a < (CS cx Δ' d c).card, P (atIn (CS cx Δ' d c) a) := by
  rw [← loc_FV_range, forall_loc_FV cx Δ' d (subset_refl _)]; simp

def Proper (t : ℕ) : Prop :=
  ∀ z ∈ FV cx Δ' d 2, ∀ w ∈ FV cx Δ' d 2, cx.I.G.Adj z w → pcol cx Δ' d t z ≠ pcol cx Δ' d t w

theorem prpf_eq_one (t : ℕ) : prpf cx Δ' d t = 1 ↔ Proper cx Δ' d t := by
  unfold prpf Proper
  rw [prod_B01_eq_one (fun a _ => B01_prod fun b _ => prf_01 cx Δ' d t a b)]
  simp only [prod_B01_eq_one (fun b _ => prf_01 cx Δ' d t _ b)]
  have e : ∀ a b, prf cx Δ' d t a b = 1 ↔
      ¬ (adjN cx.I (v0L cx Δ' d a) (v0L cx Δ' d b) ∧ czf cx Δ' d t a = czf cx Δ' d t b) := by
    intro a b; unfold prf
    rcases adjZ_01 cx (v0L cx Δ' d a) (v0L cx Δ' d b) with h1 | h1 <;>
      rcases eqZ_01 (czf cx Δ' d t a) (czf cx Δ' d t b) with h2 | h2
    all_goals
      have e1 := (adjZ_eq_one cx (i := v0L cx Δ' d a) (j := v0L cx Δ' d b))
      have e2 := (eqZ_eq_one (a := czf cx Δ' d t a) (b := czf cx Δ' d t b))
      simp only [h1, h2] at e1 e2 ⊢
      norm_num at e1 e2 ⊢
      tauto
  simp only [e, mem_range]
  have hP : ∀ z w : Fin cx.I.n, (cx.I.G.Adj z w → pcol cx Δ' d t z ≠ pcol cx Δ' d t w) ↔
      ¬ (adjN cx.I z.val w.val ∧ czf cx Δ' d t (posIn (CS cx Δ' d 2) z.val) =
        czf cx Δ' d t (posIn (CS cx Δ' d 2) w.val)) := by
    intro z w; rw [adjN_fin]; unfold pcol; tauto
  simp only [hP]
  rw [forall_FV cx Δ' d (fun z => ∀ w ∈ FV cx Δ' d 2, ¬ (adjN cx.I z w.val ∧
    czf cx Δ' d t (posIn (CS cx Δ' d 2) z) = czf cx Δ' d t (posIn (CS cx Δ' d 2) w.val)))]
  apply forall₂_congr; intro a ha
  rw [forall_FV cx Δ' d (fun w => ¬ (adjN cx.I (atIn (CS cx Δ' d 2) a) w ∧
    czf cx Δ' d t (posIn (CS cx Δ' d 2) (atIn (CS cx Δ' d 2) a)) = czf cx Δ' d t (posIn (CS cx Δ' d 2) w)))]
  apply forall₂_congr; intro b hb
  rw [(atIn_spec ha).2, (atIn_spec hb).2]; rfl

theorem cntf_pos (t v : ℕ) (hv : v < cx.I.n) : 1 ≤ cntf cx Δ' d t v ↔ (Lr cx Δ' d t ⟨v, hv⟩).Nonempty := by
  unfold cntf
  rw [sum_B01_pos (fun e _ => (eqZ_01 _ _).mul (rff_01 cx Δ' d t e))]
  constructor
  · rintro ⟨e, he, h⟩
    have he' := mem_range.1 he
    have h2 : eqZ (own cx.I e) v = 1 ∧ rff cx Δ' d t e = 1 := by
      rcases eqZ_01 (own cx.I e) v with a | a <;> rcases rff_01 cx Δ' d t e with b | b <;> simp_all
    rw [eqZ_eq_one] at h2
    have hr := h2.2; rw [rff_eq cx Δ' d t e he'] at hr
    split_ifs at hr with hm
    · have : (⟨own cx.I e, own_lt cx.I e he'⟩ : Fin cx.I.n) = ⟨v, hv⟩ := Fin.ext h2.1
      rw [this] at hm; exact ⟨_, hm⟩
    · simp at hr
  · rintro ⟨j, hj⟩
    have hL : j ∈ LN cx.I v := by
      rw [LN_lt cx.I v hv]; unfold Lr resL at hj; exact (mem_sdiff.1 hj).1
    obtain ⟨e, he, hval, ho⟩ := exists_idx cx.I _ _ hL
    refine ⟨e, mem_range.2 he, ?_⟩
    rw [rff_eq cx Δ' d t e he]
    have : (⟨own cx.I e, own_lt cx.I e he⟩ : Fin cx.I.n) = ⟨v, hv⟩ := Fin.ext ho
    rw [this, hval, if_pos hj]; simp [eqZ, ho]

theorem clsf_cases (v : ℕ) : clsf cx Δ' d v = 0 ∨ clsf cx Δ' d v = 1 ∨ clsf cx Δ' d v = 2 := by
  unfold clsf; split_ifs
  · rcases keptf_01 cx Δ' d v with h | h <;> simp [h]
  · simp

theorem mem_AV (v : Fin cx.I.n) : v ∈ AV cx Δ' d ↔ clsf cx Δ' d v.val ≠ 2 := by
  unfold AV; rw [mem_union, mem_FV, mem_FV]; unfold CS; simp only [mem_filter, mem_range, v.isLt, true_and]
  rcases clsf_cases cx Δ' d v.val with h | h | h <;> simp [h]

theorem okf_prod_eq_one (t : ℕ) :
    ∏ v ∈ range cx.I.n, okf cx Δ' d t v = 1 ↔ ∀ v ∈ AV cx Δ' d, (Lr cx Δ' d t v).Nonempty := by
  rw [prod_B01_eq_one (fun v _ => okf_01 cx Δ' d t v)]
  constructor
  · intro h v hv
    have := h v.val (mem_range.2 v.isLt)
    rw [mem_AV] at hv
    unfold okf at this; rw [if_neg hv] at this
    split_ifs at this with hc
    · exact (cntf_pos cx Δ' d t v.val v.isLt).1 hc
    · simp at this
  · intro h v hv
    have hv' := mem_range.1 hv
    unfold okf; split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd ((cntf_pos cx Δ' d t v hv').2 (h ⟨v, hv'⟩ ((mem_AV cx Δ' d _).2 h1))) h2

theorem FV1_sub_KS : FV cx Δ' d 1 ⊆ KS cx Δ' d := by
  intro v hv
  rw [mem_FV] at hv; unfold CS at hv; rw [mem_filter] at hv
  have h := hv.2; unfold clsf at h
  split_ifs at h
  · unfold keptf ind01 at h; rw [dif_pos v.isLt] at h
    split_ifs at h with hm
    · exact hm
    · simp at h
  · simp at h

theorem FV1_indep : IndepSet cx.I.G (FV cx Δ' d 1) := by
  have h1 := FV1_sub_KS cx Δ' d
  have h2 : KS cx Δ' d ⊆ SS cx Δ' := gDis_sub _ _ _ _
  have h3 := gInd_indep cx.I.G (candF cx Δ') cx.I.n
  intro u hu v hv; exact h3 u (h2 (h1 hu)) v (h2 (h1 hv))

theorem condf_iff (t0 : ℕ) :
    condf cx Δ' d (ZZ cx Δ' d) t0 ↔ Proper cx Δ' d t0 ∧ ColorableOn cx.I.G (Lr cx Δ' d t0) (AV cx Δ' d) := by
  unfold condf
  rw [B01_pos_iff ((prpf_01 cx Δ' d t0).mul (B01_prod fun v _ => okf_01 cx Δ' d t0 v)), Hs_eq]
  have hmul : ∀ a b : ℤ, B01 a → B01 b → (a * b = 1 ↔ a = 1 ∧ b = 1) := by
    intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  rw [hmul _ _ (prpf_01 cx Δ' d t0) (B01_prod fun v _ => okf_01 cx Δ' d t0 v), prpf_eq_one, okf_prod_eq_one]
  have hSA : FV cx Δ' d 1 ⊆ AV cx Δ' d := subset_union_right
  constructor
  · rintro ⟨⟨hp, hne⟩, hH⟩
    refine ⟨hp, ?_⟩
    have hne' : ∀ s ∈ FV cx Δ' d 1, (Lr cx Δ' d t0 s).Nonempty := fun s hs => hne s (hSA hs)
    rw [← HvalP_eq_Hsw _ _ _ _ _ (palA_sub cx Δ' d t0 _) hSA hne',
      HvalP_eq_Hval _ _ _ _ _ (palA_sub cx Δ' d t0 _) hSA] at hH
    exact (Hval_pos_iff _ _ _ _ hSA (FV1_indep cx Δ' d) hne').1 (by omega)
  · rintro ⟨hp, hc⟩
    have hne : ∀ v ∈ AV cx Δ' d, (Lr cx Δ' d t0 v).Nonempty := by
      obtain ⟨c, hc1, _⟩ := hc; exact fun v hv => ⟨_, hc1 v hv⟩
    have hne' : ∀ s ∈ FV cx Δ' d 1, (Lr cx Δ' d t0 s).Nonempty := fun s hs => hne s (hSA hs)
    refine ⟨⟨hp, hne⟩, ?_⟩
    rw [← HvalP_eq_Hsw _ _ _ _ _ (palA_sub cx Δ' d t0 _) hSA hne',
      HvalP_eq_Hval _ _ _ _ _ (palA_sub cx Δ' d t0 _) hSA]
    have := (Hval_pos_iff _ _ _ _ hSA (FV1_indep cx Δ' d) hne').2 hc
    omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

theorem mixed_radix (r k : ℕ → ℕ) : ∀ N, (∀ i < N, k i < r i) →
    (∑ i ∈ range N, k i * ∏ j ∈ range i, r j) < ∏ j ∈ range N, r j ∧
    ∀ i < N, (∑ i' ∈ range N, k i' * ∏ j ∈ range i', r j) / (∏ j ∈ range i, r j) % r i = k i := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (fun i hi => hk i (by omega))
    set t := ∑ i ∈ range N, k i * ∏ j ∈ range i, r j with ht
    set P := ∏ j ∈ range N, r j with hP
    have hkN := hk N (by omega)
    rw [sum_range_succ, prod_range_succ, ← ht, ← hP]
    refine ⟨?_, fun i hi => ?_⟩
    · calc t + k N * P < P + k N * P := by omega
        _ = (k N + 1) * P := by ring
        _ ≤ r N * P := Nat.mul_le_mul_right _ hkN
        _ = P * r N := by ring
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hiN
      ·
        set Pi := ∏ j ∈ range i, r j
        have hPe : P = Pi * (r i * ∏ j ∈ Ico (i + 1) N, r j) := by
          rw [hP, ← prod_range_mul_prod_Ico _ (show i + 1 ≤ N by omega), prod_range_succ]; ring
        have hPi : 0 < Pi ∨ Pi = 0 := by omega
        rcases hPi with hPi | hPi
        · rw [hPe, show k N * (Pi * (r i * ∏ j ∈ Ico (i + 1) N, r j)) =
              Pi * (k N * (r i * ∏ j ∈ Ico (i + 1) N, r j)) by ring,
            Nat.add_mul_div_left _ _ hPi,
            show k N * (r i * ∏ j ∈ Ico (i + 1) N, r j) = r i * (k N * ∏ j ∈ Ico (i + 1) N, r j) by ring,
            Nat.add_mul_mod_self_left]
          exact h2 i hi
        · exfalso; have : P = 0 := by rw [hPe, hPi, zero_mul]
          omega
      · rw [hiN]
        have hP0 : 0 < P := by omega
        rw [show t + k N * P = t + P * k N by ring, Nat.add_mul_div_left _ _ hP0, Nat.div_eq_of_lt h1, zero_add,
          Nat.mod_eq_of_lt hkN]

variable (cx : Cx) (Δ' d : ℕ)

theorem compl_FV2 : (FV cx Δ' d 2)ᶜ = AV cx Δ' d := by
  ext v; rw [mem_compl, mem_AV, mem_FV]; unfold CS; simp [v.isLt]

theorem pcol_mem (t : ℕ) (ht : t < pre cx Δ' d (CS cx Δ' d 2).card) (z : Fin cx.I.n) (hz : z ∈ FV cx Δ' d 2) :
    pcol cx Δ' d t z ∈ cx.I.L z := by
  rw [mem_FV] at hz
  have hi := posIn_lt hz
  unfold pcol czf
  have hv : v0L cx Δ' d (posIn (CS cx Δ' d 2) z.val) = z.val := atIn_posIn hz
  rw [hv, ← LN_lt cx.I z.val z.isLt, mem_LN_iff]
  refine ⟨_, ?_, rfl⟩
  have hr := rdx_pos cx Δ' d ht hi
  unfold dig; unfold rdx at hr ⊢; rw [hv] at hr ⊢
  exact Nat.mod_lt _ hr

theorem decide_iff :
    ListColorable cx.I ↔ ∃ t < pre cx Δ' d (CS cx Δ' d 2).card, condf cx Δ' d (ZZ cx Δ' d) t := by
  rw [precolor_iff cx.I (FV cx Δ' d 2), compl_FV2]
  simp only [condf_iff]
  constructor
  · rintro ⟨c, hcL, hcp, hcol⟩
    set N := (CS cx Δ' d 2).card
    let c' : ℕ → ℕ := fun v => if h : v < cx.I.n then c ⟨v, h⟩ else 0
    have hex : ∀ i, ∃ k, i < N → k < rdx cx Δ' d i ∧ colN cx.I (v0L cx Δ' d i) k = c' (v0L cx Δ' d i) := by
      intro i
      by_cases hi : i < N
      · have hlt : v0L cx Δ' d i < cx.I.n := atIn_lt cx Δ' d 2 hi
        have hz : (⟨v0L cx Δ' d i, hlt⟩ : Fin cx.I.n) ∈ FV cx Δ' d 2 := by
          rw [mem_FV]; exact (atIn_spec hi).1
        have hm : c' (v0L cx Δ' d i) ∈ LN cx.I (v0L cx Δ' d i) := by
          simp only [c']; rw [dif_pos hlt, LN_lt cx.I _ hlt]; exact hcL _ hz
        rw [mem_LN_iff] at hm
        obtain ⟨k, hk, he⟩ := hm
        exact ⟨k, fun _ => ⟨hk, he⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose k hk using hex
    obtain ⟨hlt, hdig⟩ := mixed_radix (rdx cx Δ' d) k N (fun i hi => (hk i hi).1)
    set t := ∑ i ∈ range N, k i * ∏ j ∈ range i, rdx cx Δ' d j
    have hpre : pre cx Δ' d N = ∏ j ∈ range N, rdx cx Δ' d j := rfl
    have hagree : ∀ z ∈ FV cx Δ' d 2, pcol cx Δ' d t z = c z := by
      intro z hz
      rw [mem_FV] at hz
      have hi := posIn_lt hz
      unfold pcol czf dig
      rw [show pre cx Δ' d (posIn (CS cx Δ' d 2) z.val) = ∏ j ∈ range (posIn (CS cx Δ' d 2) z.val), rdx cx Δ' d j
        from rfl, hdig _ hi, (hk _ hi).2]
      have hv : v0L cx Δ' d (posIn (CS cx Δ' d 2) z.val) = z.val := atIn_posIn hz
      simp only [c', hv, dif_pos z.isLt]
    refine ⟨t, by rw [hpre]; exact hlt, ?_, ?_⟩
    · intro z hz w hw hadj
      rw [hagree z hz, hagree w hw]; exact hcp z hz w hw hadj
    · unfold Lr; rw [resL_congr _ _ _ _ _ hagree]; exact hcol
  · rintro ⟨t, ht, hp, hcol⟩
    exact ⟨pcol cx Δ' d t, pcol_mem cx Δ' d t ht, hp, hcol⟩

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

theorem sum_ind01 {n : ℕ} (s : Finset (Fin n)) : ∑ v ∈ range n, ind01 s v = (s.card : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun v => ind01 s v)]
  have : ∀ v : Fin n, ind01 s v.val = if v ∈ s then 1 else 0 := by
    intro v; unfold ind01; rw [dif_pos v.isLt]
  rw [sum_congr rfl (fun v _ => this v), sum_boole]
  simp

variable (cx : Cx)

theorem degf_eq (v : Fin cx.I.n) : degf cx v.val = ((nbr cx.I.G v).card : ℤ) := by
  unfold degf
  rw [← Fin.sum_univ_eq_sum_range (fun j => adjf cx v.val j)]
  simp only [adjf_fin, sum_boole]
  congr 2

theorem nbr_le_of_cand {Δ' : ℕ} {v : Fin cx.I.n} (hv : v ∈ candF cx Δ') : (nbr cx.I.G v).card ≤ Δ' := by
  have h := (mem_filter.1 hv).2; rw [degf_eq] at h; exact_mod_cast h

theorem nbr_le_of_SS {Δ' : ℕ} {v : Fin cx.I.n} (hv : v ∈ SS cx Δ') : (nbr cx.I.G v).card ≤ Δ' :=
  nbr_le_of_cand cx (gInd_sub cx.I.G _ _ hv)

theorem cntKf_eq (Δ' d : ℕ) : cntKf cx Δ' d = (KS cx Δ' d).card := by
  unfold cntKf keptf; exact sum_ind01 _

theorem cntVf_eq (Δ' d : ℕ) : cntVf cx Δ' d = (V0d cx.I.G (SS cx Δ') d).card := by
  unfold cntVf
  rw [← Fin.sum_univ_eq_sum_range (fun v => 1 - lef cx Δ' d v)]
  have : ∀ v : Fin cx.I.n, 1 - lef cx Δ' d v.val = if v ∈ V0d cx.I.G (SS cx Δ') d then 1 else 0 := by
    intro v; unfold lef V0d; rw [degSf_eq]; simp only [mem_filter, mem_univ, true_and]
    split_ifs with h1 h2 h2 <;> omega
  rw [sum_congr rfl (fun v _ => this v), sum_boole]
  simp

theorem scoref_eq (Δ' C d : ℕ) : scoref cx Δ' C d = score cx.I.G (SS cx Δ') C d := by
  unfold scoref score; rw [cntKf_eq, cntVf_eq]; rfl

theorem dB_spec (Δ' C D : ℕ) (hD : 1 ≤ D) : 1 ≤ dB cx Δ' C D ∧ dB cx Δ' C D ≤ D ∧
    ∀ d, 1 ≤ d → d ≤ D → scoref cx Δ' C d ≤ scoref cx Δ' C (dB cx Δ' C D) := by
  have h := bestRec_spec (scoref cx Δ' C) (-(C * cx.I.n : ℤ) - 1) (fun d => by
    unfold scoref; have hb := cnt_bounds cx Δ' d
    have hc : (C : ℤ) * cntVf cx Δ' d ≤ C * cx.I.n := mul_le_mul_of_nonneg_left hb.2.2.2 (by positivity)
    linarith [hb.1]) D hD
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun d hd1 hd2 => ?_⟩
  unfold dB; rw [← h3]; exact h4 d hd1 hd2

theorem FV2_eq (Δ' d : ℕ) : FV cx Δ' d 2 = V0d cx.I.G (SS cx Δ') d := by
  ext v; rw [mem_FV]; unfold CS V0d clsf
  simp only [mem_filter, mem_range, v.isLt, true_and, mem_univ]
  rw [degSf_eq]
  by_cases h : ((degS cx.I.G (SS cx Δ') v : ℕ) : ℤ) ≤ (d : ℤ)
  · rw [if_pos h]
    have h' : ¬ d < degS cx.I.G (SS cx Δ') v := by omega
    simp only [h', iff_false]
    rcases keptf_01 cx Δ' d v.val with e | e <;> rw [e] <;> norm_num
  · rw [if_neg h]; simp only [true_iff]; omega

theorem KS_sub_FV1 (Δ' d : ℕ) : KS cx Δ' d ⊆ FV cx Δ' d 1 := by
  intro v hv
  rw [mem_FV]; unfold CS clsf
  simp only [mem_filter, mem_range, v.isLt, true_and]
  have hS : v ∈ SS cx Δ' := gDis_sub _ _ _ _ hv
  have h0 : degS cx.I.G (SS cx Δ') v = 0 := by
    unfold degS; rw [card_eq_zero, filter_eq_empty_iff]
    intro s hs hadj
    exact gInd_indep cx.I.G (candF cx Δ') cx.I.n s hs v hS hadj
  rw [degSf_eq, h0, if_pos (by simp)]
  unfold keptf ind01; rw [dif_pos v.isLt, if_pos hv]

theorem FV1_eq (Δ' d : ℕ) : FV cx Δ' d 1 = KS cx Δ' d :=
  Subset.antisymm (FV1_sub_KS cx Δ' d) (KS_sub_FV1 cx Δ' d)

theorem FV0_disj2 (Δ' d : ℕ) : Disjoint (FV cx Δ' d 0) (FV cx Δ' d 2) := by
  rw [disjoint_left]; intro v h0 h2
  rw [mem_FV] at h0 h2; unfold CS at h0 h2; rw [mem_filter] at h0 h2
  rw [h0.2] at h2; norm_num at h2

theorem card_FV012 (Δ' d : ℕ) :
    (FV cx Δ' d 0).card + (FV cx Δ' d 1).card + (FV cx Δ' d 2).card = cx.I.n := by
  have h1 := card_compl (FV cx Δ' d 2)
  rw [compl_FV2] at h1; unfold AV at h1
  rw [card_union_of_disjoint (FV_disj01 cx Δ' d)] at h1
  have h2 : (FV cx Δ' d 2).card ≤ cx.I.n := by
    have := card_le_univ (FV cx Δ' d 2); simpa using this
  simp only [Fintype.card_fin] at h1; omega

noncomputable def Ysum (Δ' d : ℕ) : ℕ :=
  ∑ x ∈ range (2 ^ (CS cx Δ' d 0).card), 2 ^ (TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)).card

theorem Ysum_eq (Δ' d : ℕ) : (Ysum cx Δ' d : ℝ) =
    ∑ V ∈ (FV cx Δ' d 0).powerset, (2 : ℝ) ^ (TS cx.I.G (FV cx Δ' d 1) V).card := by
  unfold Ysum; push_cast
  have e : ∀ x ∈ range (2 ^ (CS cx Δ' d 0).card),
      (2 : ℝ) ^ (TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)).card =
      (fun B => (2 : ℝ) ^ (TS cx.I.G (FV cx Δ' d 1) (loc (FV cx Δ' d 0) B)).card) (bits x) := by
    intro x hx
    have hsub : TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1) ⊆ range (FV cx Δ' d 1).card := by
      rw [card_FV]; exact TLset_full_sub cx Δ' d x
    simp only
    rw [← loc_TLset_full cx Δ' d (mem_range.1 hx), card_loc hsub]
  rw [sum_congr rfl e, sum_bits_range (CS cx Δ' d 0).card
    (fun B => (2 : ℝ) ^ (TS cx.I.G (FV cx Δ' d 1) (loc (FV cx Δ' d 0) B)).card)]
  have hB0 : range (CS cx Δ' d 0).card ⊆ range (FV cx Δ' d 0).card := by rw [card_FV]
  rw [sum_loc_powerset (FV cx Δ' d 0) _ hB0 (fun T => (2 : ℝ) ^ (TS cx.I.G (FV cx Δ' d 1) T).card),
    loc_FV_range]

theorem Ysum_le (Δ' d : ℕ) :
    (Ysum cx Δ' d : ℝ) ≤ 2 ^ (FV cx Δ' d 0).card * (2 - (1 / 2 : ℝ) ^ Δ') ^ (FV cx Δ' d 1).card := by
  rw [Ysum_eq]
  apply sum_two_pow_TS
  · intro s hs t ht hst
    rw [FV1_eq] at hs ht
    have h := gDis_disj cx.I.G (SS cx Δ') (V0d cx.I.G (SS cx Δ') d) cx.I.n s hs t ht hst
    have hm : ∀ u, nbr cx.I.G u ∩ FV cx Δ' d 0 ⊆ nbr cx.I.G u \ V0d cx.I.G (SS cx Δ') d := by
      intro u w hw
      rw [mem_inter] at hw
      rw [mem_sdiff, ← FV2_eq]
      exact ⟨hw.1, disjoint_left.1 (FV0_disj2 cx Δ' d) hw.2⟩
    exact h.mono (hm s) (hm t)
  · intro s hs
    rw [FV1_eq] at hs
    exact (card_le_card inter_subset_left).trans (nbr_le_of_SS cx (gDis_sub _ _ _ _ hs))

theorem pre_le_pow (Δ' d k : ℕ) (hk : MaxListLE k cx.I) :
    pre cx Δ' d (CS cx Δ' d 2).card ≤ k ^ (CS cx Δ' d 2).card := by
  unfold pre
  calc _ ≤ ∏ _i ∈ range (CS cx Δ' d 2).card, k := prod_le_prod' (fun i _ => by
          unfold rdx szN LN; split_ifs
          · exact hk _
          · simp)
    _ = _ := by simp

theorem alpha_bound (α Δ : ℝ) (hB : IsBoundedGraph α Δ cx.I.G) :
    α * cx.I.n ≤ (((max ⌊Δ⌋₊ 1 : ℕ) : ℝ) + 1) * (SS cx (max ⌊Δ⌋₊ 1)).card := by
  set Δ' := max ⌊Δ⌋₊ 1
  have hsub : (univ.filter fun v : Fin cx.I.n => (cx.I.G.degree v : ℝ) ≤ Δ) ⊆ candF cx Δ' := by
    intro v hv; rw [mem_filter] at hv; unfold candF; rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
    rw [degf_eq]; exact_mod_cast nbr_card_of_degree cx.I.G v Δ hv.2
  have h1 := card_le_card hsub
  have h2 := gInd_card cx.I.G (candF cx Δ') Δ' (fun v hv => nbr_le_of_cand cx hv)
  unfold IsBoundedGraph at hB
  have h3 : (((univ.filter fun v : Fin cx.I.n => (cx.I.G.degree v : ℝ) ≤ Δ).card : ℕ) : ℝ) ≤
      ((Δ' + 1) * (SS cx Δ').card : ℕ) := by unfold SS; exact_mod_cast h1.trans h2
  push_cast at h3
  linarith

theorem kY_le (k : ℕ) (hk : 1 ≤ k) (α Δ : ℝ) (hα : 0 < α) (hL : MaxListLE k cx.I)
    (hB : IsBoundedGraph α Δ cx.I.G) (C : ℕ)
    (hC : (k : ℝ) * (1 - (1 / 2 : ℝ) ^ (max ⌊Δ⌋₊ 1 + 1)) ^ C ≤ 1) :
    ((k ^ (CS cx (max ⌊Δ⌋₊ 1) (dB cx (max ⌊Δ⌋₊ 1) C (Dval (max ⌊Δ⌋₊ 1) C)) 2).card *
      Ysum cx (max ⌊Δ⌋₊ 1) (dB cx (max ⌊Δ⌋₊ 1) C (Dval (max ⌊Δ⌋₊ 1) C)) : ℕ) : ℝ) ≤
      (2 * (1 - (1 / 2 : ℝ) ^ (max ⌊Δ⌋₊ 1 + 1)) ^
        (α / (((max ⌊Δ⌋₊ 1 : ℕ) + 1) * Dval (max ⌊Δ⌋₊ 1) C))) ^ cx.I.n := by
  set Δ' := max ⌊Δ⌋₊ 1 with hΔ'
  have hΔ1 : 1 ≤ Δ' := le_max_right _ _
  set D := Dval Δ' C with hDdef
  have hD1 : 1 ≤ D := by rw [hDdef]; unfold Dval; exact Nat.one_le_pow _ _ (by norm_num)
  set d := dB cx Δ' C D with hd
  obtain ⟨_, _, hbest⟩ := dB_spec cx Δ' C D hD1
  obtain ⟨d0, hd01, hd0D, hrem⟩ := removal cx.I.G (SS cx Δ') Δ' C hΔ1 (fun s hs => nbr_le_of_SS cx hs)
  have hsc : ((SS cx Δ').card : ℝ) / D ≤ (score cx.I.G (SS cx Δ') C d : ℝ) := by
    refine hrem.trans ?_
    have := hbest d0 hd01 hd0D
    rw [scoref_eq, scoref_eq] at this
    exact_mod_cast this
  have hscore_eq : score cx.I.G (SS cx Δ') C d = ((FV cx Δ' d 1).card : ℤ) - C * (FV cx Δ' d 2).card := by
    unfold score; rw [FV1_eq, FV2_eq]; rfl
  rw [hscore_eq] at hsc
  have hpart := card_FV012 cx Δ' d
  have hca := cost_arith k Δ' C cx.I.n (FV cx Δ' d 2).card 0 (FV cx Δ' d 1).card (SS cx Δ').card α hk hΔ1 hC
    (by omega) (by push_cast at hsc ⊢; simpa using hsc) (alpha_bound cx α Δ hB) hα.le
  refine le_trans ?_ hca
  have hY := Ysum_le cx Δ' d
  rw [card_FV] at hY
  have e0 : cx.I.n - (FV cx Δ' d 2).card - 0 - (FV cx Δ' d 1).card = (FV cx Δ' d 0).card := by omega
  rw [e0, card_FV, card_FV, card_FV]
  rw [card_FV] at hY
  push_cast
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ (CS cx Δ' d 2).card := by positivity
  calc (k : ℝ) ^ (CS cx Δ' d 2).card * (Ysum cx Δ' d : ℝ)
      ≤ (k : ℝ) ^ (CS cx Δ' d 2).card * (2 ^ (CS cx Δ' d 0).card * (2 - (1 / 2 : ℝ) ^ Δ') ^ (CS cx Δ' d 1).card) :=
        mul_le_mul_of_nonneg_left hY hk0
    _ = _ := by ring

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB

section Bnd
variable {M : ℕ}

theorem bY (hM : 128 ≤ M) {Y : ℕ} (hY : 1 ≤ Y) (j : ℕ) : 1 ≤ M ^ j * Y :=
  Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem bigY (hM : 128 ≤ M) {Y j : ℕ} (hY : 1 ≤ Y) (hj : 1 ≤ j) : 128 ≤ M ^ j * Y := by
  have h1 : M ≤ M ^ j := Nat.le_self_pow (by omega) M
  have h2 : M ^ j ≤ M ^ j * Y := Nat.le_mul_of_pos_right _ hY
  omega

theorem fcG (hM : 128 ≤ M) {a A S Tb j Y : ℕ} (ha : a ≤ A) (hA : 1 ≤ A) (hS : S ≤ 8) (hY : 1 ≤ Y)
    (hT : Tb ≤ M ^ j * Y) : forCost a S Tb ≤ M ^ (j + 1) * (A * Y) := by
  rw [forCost_le']
  have hX := bY hM hY j
  obtain ⟨X, hXd⟩ : ∃ X, X = M ^ j * Y := ⟨_, rfl⟩
  rw [← hXd] at hX hT
  have h1 : a * (Tb + S + 9) ≤ A * (X + 17) := Nat.mul_le_mul ha (by omega)
  have h2 : A * (X + 17) + S + 7 ≤ 33 * (A * X) := by nlinarith
  have h3 : 33 * (A * X) ≤ M * (A * X) := Nat.mul_le_mul_right _ (by omega)
  have e : M ^ (j + 1) * (A * Y) = M * (A * X) := by rw [hXd, pow_succ]; ring
  rw [e]; omega

theorem fc (hM : 128 ≤ M) {a S Tb j Y : ℕ} (ha : a ≤ M) (hS : S ≤ 8) (hY : 1 ≤ Y)
    (hT : Tb ≤ M ^ j * Y) : forCost a S Tb ≤ M ^ (j + 2) * Y := by
  have := fcG hM ha (by omega) hS hY hT
  rw [show M ^ (j + 2) * Y = M ^ (j + 1) * (M * Y) by ring]; exact this

theorem fcE (hM : 128 ≤ M) {l S Tb j : ℕ} (hS : S ≤ 8) (hT : Tb ≤ M ^ j * 1) :
    forCost (2 ^ l) S Tb ≤ M ^ (j + 1) * 2 ^ l := by
  have := fcG hM (le_refl (2 ^ l)) Nat.one_le_two_pow hS le_rfl hT
  simpa using this

theorem sumk (hM : 128 ≤ M) {X k j Y : ℕ} (h : X ≤ k * (M ^ j * Y)) (hk : k ≤ 128) :
    X ≤ M ^ (j + 1) * Y := by
  have e : M ^ (j + 1) * Y = M * (M ^ j * Y) := by rw [pow_succ]; ring
  rw [e]; exact h.trans (Nat.mul_le_mul_right _ (by omega))

theorem mo (hM : 128 ≤ M) {X j j' Y Y' : ℕ} (h : X ≤ M ^ j * Y) (hj : j ≤ j') (hYY : Y ≤ Y') :
    X ≤ M ^ j' * Y' :=
  h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hj) hYY)

theorem cst (hM : 128 ≤ M) {c : ℕ} (hc : c ≤ 128) : c ≤ M ^ 1 * 1 := by simp; omega

theorem fV (hM : 128 ≤ M) {N S : ℕ} {Tb f : ℕ → ℕ} {j Y : ℕ} (hT : ∀ x < N, Tb x ≤ M ^ j * f x)
    (hN : N ≤ Y) (hf : ∑ x ∈ range N, f x ≤ Y) (hS : S ≤ 8) (hY : 1 ≤ Y) :
    forCostV N S Tb ≤ M ^ (j + 1) * Y := by
  unfold forCostV
  have h1 : ∑ x ∈ range N, (Tb x + 4 + (1 + (S + 2)) + 2) = ∑ x ∈ range N, Tb x + N * (S + 9) := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]; simp; ring
  have h2 : ∑ x ∈ range N, Tb x ≤ M ^ j * Y := by
    calc ∑ x ∈ range N, Tb x ≤ ∑ x ∈ range N, M ^ j * f x := sum_le_sum fun x hx => hT x (mem_range.1 hx)
      _ = M ^ j * ∑ x ∈ range N, f x := by rw [mul_sum]
      _ ≤ M ^ j * Y := Nat.mul_le_mul_left _ hf
  have hX := bY hM hY j
  have h3 : N * (S + 9) ≤ 17 * (M ^ j * Y) := by
    have : N ≤ M ^ j * Y := hN.trans (by nlinarith [Nat.one_le_pow j M (by omega)])
    nlinarith
  rw [h1]
  exact sumk hM (k := 33) (by omega) (by norm_num)

end Bnd

section Costs
variable {M : ℕ} (hM : 128 ≤ M)
include hM

theorem TLBc_le {m : ℕ} (hm : m ≤ M) : TLBc m ≤ M ^ 4 * 1 := by
  have := fc hM hm (S := 1) (by norm_num) le_rfl (cst hM (c := 35) (by norm_num))
  unfold TLBc; exact sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 3) (by norm_num); omega) (by norm_num)

theorem TLc_le {m q : ℕ} (hm : m ≤ M) (hq : q ≤ M) : TLc m q ≤ M ^ 7 * 1 := by
  have := fc hM hq (S := 1) (by norm_num) le_rfl (TLBc_le hM hm)
  unfold TLc; exact sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 6) (by norm_num); omega) (by norm_num)

theorem G0c_le {m : ℕ} (hm : m ≤ M) : G0c m ≤ M ^ 6 * 1 := by
  have h1 := fc hM hm (S := 1) (by norm_num) le_rfl (cst hM (c := 32) (by norm_num))
  have h2 := fc hM hm (S := 1) (by norm_num) le_rfl (cst hM (c := 71) (by norm_num))
  have h3 := fc hM hm (S := 1) (by norm_num) le_rfl h2
  have h1' := mo hM h1 (show 3 ≤ 5 by norm_num) le_rfl
  unfold G0c; exact sumk hM (k := 3) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 5) (by norm_num); omega) (by norm_num)

theorem INITXc_le {m q len : ℕ} (hm : m ≤ M) (hq : q ≤ M) (hl : len ≤ M) :
    INITXc m q len ≤ M ^ 8 * 2 ^ len := by
  have h0 := fc hM hl (S := 1) (by norm_num) le_rfl (cst hM (c := 50) (by norm_num))
  have h1 : 2 + forCost len 1 50 + 9 ≤ M ^ 4 * 1 :=
    sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 3) (by norm_num); omega) (by norm_num)
  have h2 := fcE hM (l := len) (S := 8) (by norm_num) h1
  have hY : 1 ≤ 2 ^ len := Nat.one_le_two_pow
  have a1 := mo hM (G0c_le hM hm) (show 6 ≤ 7 by norm_num) hY
  have a2 := mo hM (TLc_le hM hm hq) (show 7 ≤ 7 by norm_num) hY
  have a3 := mo hM h2 (show 5 ≤ 7 by norm_num) le_rfl
  unfold INITXc; exact sumk hM (k := 3) (by (try simp only [Nat.reduceAdd] at *); omega) (by norm_num)

theorem ZETAXc_le {m q len : ℕ} (hm : m ≤ M) (hq : q ≤ M) (hl : len ≤ M) :
    ZETAXc m q len ≤ M ^ 8 * 2 ^ len := by
  have h0 := fc hM hl (S := 1) (by norm_num) le_rfl (cst hM (c := 50) (by norm_num))
  have h1 : 2 + forCost len 1 50 + (8 + 16) ≤ M ^ 4 * 1 :=
    sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 3) (by norm_num); omega) (by norm_num)
  have h2 := fcE hM (l := len) (S := 8) (by norm_num) h1
  have hY : 1 ≤ 2 ^ len := Nat.one_le_two_pow
  have a2 := mo hM (TLc_le hM hm hq) (show 7 ≤ 7 by norm_num) hY
  have a3 := mo hM h2 (show 5 ≤ 7 by norm_num) le_rfl
  have a4 := bigY hM (M := M) hY (j := 7) (by norm_num)
  unfold ZETAXc; exact sumk hM (k := 3) (by (try simp only [Nat.reduceAdd] at *); omega) (by norm_num)

theorem HPBc_le {len : ℕ} (hl : len ≤ M) : HPBc len ≤ M ^ 4 * 1 := by
  have h0 := fc hM hl (S := 1) (by norm_num) le_rfl (cst hM (c := 50) (by norm_num))
  unfold HPBc; exact sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 3) (by norm_num); omega) (by norm_num)

theorem HTAUc_le {len N : ℕ} (hl : len ≤ M) (hN : N ≤ M) : HTAUc len N ≤ M ^ 7 * 1 := by
  have h0 := fc hM hl (S := 1) (by norm_num) le_rfl (cst hM (c := 15) (by norm_num))
  have h1 := fc hM hN (S := 1) (by norm_num) le_rfl (HPBc_le hM hl)
  have h0' := mo hM h0 (show 3 ≤ 6 by norm_num) le_rfl
  unfold HTAUc; exact sumk hM (k := 3) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 6) (by norm_num); omega) (by norm_num)

theorem HXc_le {m q len N : ℕ} (hm : m ≤ M) (hq : q ≤ M) (hl : len ≤ M) (hN : N ≤ M) :
    HXc m q len N ≤ M ^ 9 * 2 ^ len := by
  have h0 := fc hM hm (S := 1) (by norm_num) le_rfl (cst hM (c := 15) (by norm_num))
  have h2 := fcE hM (l := len) (S := 8) (by norm_num) (HTAUc_le hM hl hN)
  have hY : 1 ≤ 2 ^ len := Nat.one_le_two_pow
  have a1 := mo hM h0 (show 3 ≤ 8 by norm_num) hY
  have a2 := mo hM (TLc_le hM hm hq) (show 7 ≤ 8 by norm_num) hY
  have a4 := bigY hM (M := M) hY (j := 8) (by norm_num)
  unfold HXc; exact sumk hM (k := 4) (by (try simp only [Nat.reduceAdd] at *); omega) (by norm_num)

theorem NEc_le {N : ℕ} (hN : N ≤ M) : NEc N ≤ M ^ 4 * 1 := by
  have h0 := fc hM hN (S := 1) (by norm_num) le_rfl (cst hM (c := 41) (by norm_num))
  unfold NEc; exact sumk hM (k := 3) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 3) (by norm_num); omega) (by norm_num)

theorem HASc_le {N : ℕ} (hN : N ≤ M) : HASc N ≤ M ^ 4 * 1 := by
  have h0 := fc hM hN (S := 1) (by norm_num) le_rfl (cst hM (c := 85) (by norm_num))
  unfold HASc; exact sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 3) (by norm_num); omega) (by norm_num)

theorem COLBc_le {n N : ℕ} (hn : n ≤ M) (hN : N ≤ M) : COLBc n N ≤ M ^ 8 * 1 := by
  have h1 : 9 + HASc N + 13 ≤ M ^ 5 * 1 := by
    have := HASc_le hM hN; exact sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 4) (by norm_num); omega) (by norm_num)
  have h2 := fc hM hn (S := 1) (by norm_num) le_rfl h1
  unfold COLBc; exact sumk hM (k := 3) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 7) (by norm_num); omega) (by norm_num)

theorem GDISc_le {n : ℕ} (hn : n ≤ M) : GDISc n ≤ M ^ 8 * 1 := by
  have h1 := fc hM hn (S := 1) (by norm_num) le_rfl (cst hM (c := 69) (by norm_num))
  have h2 := fc hM hn (S := 1) (by norm_num) le_rfl h1
  have h3 : 9 + forCost n 1 (forCost n 1 69) + 9 ≤ M ^ 6 * 1 :=
    sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 5) (by norm_num); omega) (by norm_num)
  unfold GDISc; exact fc hM hn (S := 1) (by norm_num) le_rfl h3

theorem BESTBc_le {n : ℕ} (hn : n ≤ M) : BESTBc n ≤ M ^ 9 * 1 := by
  have h0 := GDISc_le hM hn
  have h1 := fc hM hn (S := 1) (by norm_num) le_rfl (cst hM (c := 11) (by norm_num))
  have h2 := fc hM hn (S := 1) (by norm_num) le_rfl (cst hM (c := 16) (by norm_num))
  have h1' := mo hM h1 (show 3 ≤ 8 by norm_num) le_rfl
  have h2' := mo hM h2 (show 3 ≤ 8 by norm_num) le_rfl
  unfold BESTBc; exact sumk hM (k := 4) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 8) (by norm_num); omega) (by norm_num)

theorem FINALc_le {n : ℕ} (hn : n ≤ M) : FINALc n ≤ M ^ 9 * 1 := by
  have h0 := GDISc_le hM hn
  have h1 := fc hM hn (S := 1) (by norm_num) le_rfl (cst hM (c := 50) (by norm_num))
  have h1' := mo hM h1 (show 3 ≤ 8 by norm_num) le_rfl
  unfold FINALc; exact sumk hM (k := 3) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 8) (by norm_num); omega) (by norm_num)

theorem PVBc_le {s : ℕ} (hs : s ≤ M) : PVBc s ≤ M ^ 4 * 1 := by
  have h0 := fc hM hs (S := 1) (by norm_num) le_rfl (cst hM (c := PKB.cost) (by rw [show PKB.cost = 27 from rfl]; norm_num))
  unfold PVBc; exact sumk hM (k := 2) (by (try simp only [Nat.reduceAdd] at *); have := bigY hM (M := M) le_rfl (j := 3) (by norm_num); omega) (by norm_num)

end Costs

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB

theorem forCostV_fc {N S B : ℕ} {Tb : ℕ → ℕ} (h : ∀ j < N, Tb j ≤ B) : forCostV N S Tb ≤ forCost N S B := by
  rw [forCost_le']; exact forCostV_le h

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def lenF (x : ℕ) : ℕ := (TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)).card

theorem Ysum_ge : 2 ^ (CS cx Δ' d 0).card ≤ Ysum cx Δ' d := by
  unfold Ysum
  calc 2 ^ (CS cx Δ' d 0).card = ∑ _x ∈ range (2 ^ (CS cx Δ' d 0).card), 1 := by simp
    _ ≤ _ := sum_le_sum fun x _ => Nat.one_le_two_pow

theorem TL_mono (x SX : ℕ) (hSX : SX < 2 ^ (CS cx Δ' d 1).card) :
    (TLset cx Δ' d x SX).card ≤ lenF cx Δ' d x := by
  unfold lenF
  apply card_le_card
  intro s hs
  unfold TLset at hs ⊢
  rw [mem_filter] at hs ⊢
  refine ⟨hs.1, ?_, hs.2.2⟩
  rw [Nat.testBit_two_pow_sub_one]; simpa using mem_range.1 hs.1

theorem lenF_le (x : ℕ) : lenF cx Δ' d x ≤ cx.L := by
  unfold lenF
  have h1 := card_le_card (TLset_sub cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1))
  have h2 := CS_card_le cx Δ' d 1
  have h3 := cx.n_le_L
  simp at h1; omega

section
variable {M : ℕ} (hM : 128 ≤ M) (hLM : cx.L ≤ M)
include hM hLM

theorem TBLc_le (len : ℕ → ℕ) (hlen : ∀ x < 2 ^ (CS cx Δ' d 0).card, len x ≤ lenF cx Δ' d x) :
    TBLc (CS cx Δ' d 0).card (CS cx Δ' d 1).card len ≤ M ^ 12 * Ysum cx Δ' d := by
  have hm : (CS cx Δ' d 0).card ≤ M := by have := CS_card_le cx Δ' d 0; have := cx.n_le_L; omega
  have hq : (CS cx Δ' d 1).card ≤ M := by have := CS_card_le cx Δ' d 1; have := cx.n_le_L; omega
  have hY1 : 1 ≤ Ysum cx Δ' d := (Nat.one_le_two_pow).trans (Ysum_ge cx Δ' d)
  have hb : ∀ x < 2 ^ (CS cx Δ' d 0).card, 2 ^ len x ≤ 2 ^ lenF cx Δ' d x :=
    fun x hx => Nat.pow_le_pow_right (by norm_num) (hlen x hx)
  have hl : ∀ x < 2 ^ (CS cx Δ' d 0).card, len x ≤ M :=
    fun x hx => (hlen x hx).trans ((lenF_le cx Δ' d x).trans hLM)
  have hf : ∑ x ∈ range (2 ^ (CS cx Δ' d 0).card), 2 ^ lenF cx Δ' d x ≤ Ysum cx Δ' d := le_of_eq rfl
  have h1 : forCostV (2 ^ (CS cx Δ' d 0).card) 1 (fun x => INITXc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (len x))
      ≤ M ^ 9 * Ysum cx Δ' d :=
    fV hM (f := fun x => 2 ^ lenF cx Δ' d x) (j := 8)
      (fun x hx => (INITXc_le hM hm hq (hl x hx)).trans (Nat.mul_le_mul_left _ (hb x hx)))
      (Ysum_ge cx Δ' d) hf (by norm_num) hY1
  have h2 : forCostV (2 ^ (CS cx Δ' d 0).card) 1 (fun x => ZETAXc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (len x))
      ≤ M ^ 9 * Ysum cx Δ' d :=
    fV hM (f := fun x => 2 ^ lenF cx Δ' d x) (j := 8)
      (fun x hx => (ZETAXc_le hM hm hq (hl x hx)).trans (Nat.mul_le_mul_left _ (hb x hx)))
      (Ysum_ge cx Δ' d) hf (by norm_num) hY1
  have h3 : forCost (CS cx Δ' d 0).card 1 (forCostV (2 ^ (CS cx Δ' d 0).card) 1
      (fun x => ZETAXc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (len x))) ≤ M ^ 11 * Ysum cx Δ' d :=
    fc hM hm (by norm_num) hY1 h2
  have h1' := mo hM h1 (show 9 ≤ 11 by norm_num) le_rfl
  have hB := bigY hM (M := M) hY1 (j := 11) (by norm_num)
  unfold TBLc; exact sumk hM (k := 3) (by omega) (by norm_num)

theorem TABc_le (SXf : ℕ → ℕ) (hSX : ∀ p < NE cx.I, SXf p < 2 ^ (CS cx Δ' d 1).card) :
    TABc cx Δ' d (CS cx Δ' d 0).card (CS cx Δ' d 1).card SXf (NE cx.I) ≤ M ^ 15 * Ysum cx Δ' d := by
  have hY1 : 1 ≤ Ysum cx Δ' d := (Nat.one_le_two_pow).trans (Ysum_ge cx Δ' d)
  have hN : NE cx.I ≤ M := by have := cx.NE_le; omega
  have hB := bigY hM (M := M) hY1 (j := 12) (by norm_num)
  have hp : ∀ p < NE cx.I, 1 + 8 + (TBLc (CS cx Δ' d 0).card (CS cx Δ' d 1).card
      (fun x => (TLset cx Δ' d x (SXf p)).card) + 0 + 2) ≤ M ^ 13 * Ysum cx Δ' d := by
    intro p hp
    have := TBLc_le cx Δ' d hM hLM (fun x => (TLset cx Δ' d x (SXf p)).card)
      (fun x _ => TL_mono cx Δ' d x (SXf p) (hSX p hp))
    exact sumk hM (k := 2) (by omega) (by norm_num)
  unfold TABc
  exact (forCostV_fc hp).trans (fc hM hN (by norm_num) hY1 le_rfl)

theorem HSUMc_le :
    HSUMc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (NE cx.I)
      (fun x => (TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)).card) ≤ M ^ 11 * Ysum cx Δ' d := by
  have hm : (CS cx Δ' d 0).card ≤ M := by have := CS_card_le cx Δ' d 0; have := cx.n_le_L; omega
  have hq : (CS cx Δ' d 1).card ≤ M := by have := CS_card_le cx Δ' d 1; have := cx.n_le_L; omega
  have hN : NE cx.I ≤ M := by have := cx.NE_le; omega
  have hY1 : 1 ≤ Ysum cx Δ' d := (Nat.one_le_two_pow).trans (Ysum_ge cx Δ' d)
  have h1 : forCostV (2 ^ (CS cx Δ' d 0).card) 1 (fun x => HXc (CS cx Δ' d 0).card (CS cx Δ' d 1).card
      ((TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)).card) (NE cx.I)) ≤ M ^ 10 * Ysum cx Δ' d :=
    fV hM (f := fun x => 2 ^ lenF cx Δ' d x) (j := 9)
      (fun x _ => HXc_le hM hm hq ((lenF_le cx Δ' d x).trans hLM) hN)
      (Ysum_ge cx Δ' d) le_rfl (by norm_num) hY1
  have hB := bigY hM (M := M) hY1 (j := 10) (by norm_num)
  unfold HSUMc; beta_reduce; exact sumk hM (k := 2) (by omega) (by norm_num)

theorem BODYc_le (t0 : ℕ) : BODYc cx Δ' d t0 ≤ M ^ 17 * Ysum cx Δ' d := by
  have hv : (CS cx Δ' d 2).card ≤ M := by have := CS_card_le cx Δ' d 2; have := cx.n_le_L; omega
  have hn : cx.I.n ≤ M := by have := cx.n_le_L; omega
  have hN : NE cx.I ≤ M := by have := cx.NE_le; omega
  have hY1 : 1 ≤ Ysum cx Δ' d := (Nat.one_le_two_pow).trans (Ysum_ge cx Δ' d)
  have b1 := fc hM hv (S := 1) (by norm_num) le_rfl (cst hM (c := 55) (by norm_num))
  have b2a := fc hM hv (S := 1) (by norm_num) le_rfl (cst hM (c := 78) (by norm_num))
  have b2 := fc hM hv (S := 1) (by norm_num) le_rfl b2a
  have b3a := fc hM hv (S := 1) (by norm_num) le_rfl (cst hM (c := 69) (by norm_num))
  have b3b : 2 + (9 + forCost (CS cx Δ' d 2).card 1 69) + 9 ≤ M ^ 4 * 1 := by
    have := bigY hM (M := M) le_rfl (j := 3) (by norm_num)
    exact sumk hM (k := 2) (by simp only [Nat.reduceAdd] at *; omega) (by norm_num)
  have b3 := fc hM hN (S := 1) (by norm_num) le_rfl b3b
  have b4 := fc hM hn (S := 1) (by norm_num) le_rfl (NEc_le hM hN)
  have b5 := fc hM hN (S := 1) (by norm_num) le_rfl (COLBc_le hM hn hN)
  have b6 := TABc_le cx Δ' d hM hLM (sxN cx Δ' d t0) (fun p _ => mskN_lt cx Δ' d _ _ _ _)
  have b7 := HSUMc_le cx Δ' d hM hLM
  simp only [Nat.reduceAdd] at b1 b2 b3 b4 b5
  have c1 := mo hM b1 (show 3 ≤ 16 by norm_num) hY1
  have c2 := mo hM b2 (show 5 ≤ 16 by norm_num) hY1
  have c3 := mo hM b3 (show 6 ≤ 16 by norm_num) hY1
  have c4 := mo hM b4 (show 6 ≤ 16 by norm_num) hY1
  have c5 := mo hM b5 (show 10 ≤ 16 by norm_num) hY1
  have c6 := mo hM b6 (show 15 ≤ 16 by norm_num) le_rfl
  have c7 := mo hM b7 (show 11 ≤ 16 by norm_num) le_rfl
  have hB := bigY hM (M := M) hY1 (j := 16) (by norm_num)
  unfold BODYc; exact sumk hM (k := 9) (by omega) (by norm_num)

theorem MAINc_le (C D k : ℕ) (hD : D ≤ M) (hk : 1 ≤ k)
    (hpre : pre cx Δ' (dB cx Δ' C D) (CS cx Δ' (dB cx Δ' C D) 2).card ≤ k ^ (CS cx Δ' (dB cx Δ' C D) 2).card) :
    proCost cx.L + 3 + MAINc cx Δ' C D + emCost 1 ≤
      M ^ 20 * (k ^ (CS cx Δ' (dB cx Δ' C D) 2).card * Ysum cx Δ' (dB cx Δ' C D)) := by
  set d := dB cx Δ' C D with hd
  set X := k ^ (CS cx Δ' d 2).card * Ysum cx Δ' d with hX
  have hv : (CS cx Δ' d 2).card ≤ M := by have := CS_card_le cx Δ' d 2; have := cx.n_le_L; omega
  have hn : cx.I.n ≤ M := by have := cx.n_le_L; omega
  have hN : NE cx.I ≤ M := by have := cx.NE_le; omega
  have hY1 : 1 ≤ Ysum cx Δ' d := (Nat.one_le_two_pow).trans (Ysum_ge cx Δ' d)
  have hK1 : 1 ≤ k ^ (CS cx Δ' d 2).card := Nat.one_le_pow _ _ hk
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.mul_le_mul hK1 hY1

  have p1 : PARSEc cx ≤ M ^ 7 * 1 := by
    have h1 : ∀ v < cx.I.n, PVBc (szN cx.I v) ≤ M ^ 4 * 1 :=
      fun v hv' => PVBc_le hM ((szN_le cx hv').trans hLM)
    have h2 := (forCostV_fc (S := 1) h1).trans (fc hM hn (by norm_num) le_rfl le_rfl)
    have := bigY hM (M := M) le_rfl (j := 6) (by norm_num)
    unfold PARSEc; exact sumk hM (k := 2) (by simp only [Nat.reduceAdd] at *; omega) (by norm_num)
  have lp : ∀ c' a c, a ≤ M → c ≤ 128 → c' ≤ 64 → forCost a 1 (c' + forCost a 1 c + 9) ≤ M ^ 6 * 1 := by
    intro c' a c ha hc hc'
    have h1 := fc hM ha (S := 1) (by norm_num) le_rfl (cst hM hc)
    have := bigY hM (M := M) le_rfl (j := 3) (by norm_num)
    have h2 : c' + forCost a 1 c + 9 ≤ M ^ 4 * 1 :=
      sumk hM (k := 2) (by simp only [Nat.reduceAdd] at *; omega) (by norm_num)
    exact fc hM ha (by norm_num) le_rfl h2
  have a1 := lp 2 (NE cx.I) 38 hN (by norm_num) (by norm_num)
  have a2 := lp 2 cx.I.n 13 hn (by norm_num) (by norm_num)
  have a3 := lp 40 cx.I.n 24 hn (by norm_num) (by norm_num)
  have a4 := lp 2 cx.I.n 22 hn (by norm_num) (by norm_num)
  have a5 := fc hM hD (S := 1) (by norm_num) le_rfl (BESTBc_le hM hn)
  have a6 := FINALc_le hM hn
  have a7 : SETUPc cx Δ' d ≤ M ^ 4 * 1 := by
    have h1 := fc hM hn (S := 1) (by norm_num) le_rfl (cst hM (c := 35) (by norm_num))
    have h2 := fc hM hn (S := 1) (by norm_num) le_rfl (cst hM (c := 20) (by norm_num))
    have h3 := fc hM hv (S := 1) (by norm_num) le_rfl (cst hM (c := 18) (by norm_num))
    have := bigY hM (M := M) le_rfl (j := 3) (by norm_num)
    unfold SETUPc; exact sumk hM (k := 7) (by simp only [Nat.reduceAdd] at *; omega) (by norm_num)
  have a8 : forCostV (pre cx Δ' d (CS cx Δ' d 2).card) 1 (BODYc cx Δ' d) ≤ M ^ 18 * X := by
    have h1 := forCostV_fc (S := 1) (N := pre cx Δ' d (CS cx Δ' d 2).card)
      (fun t0 _ => BODYc_le cx Δ' d hM hLM t0)
    have h2 : forCost (pre cx Δ' d (CS cx Δ' d 2).card) 1 (M ^ 17 * Ysum cx Δ' d) ≤
        forCost (k ^ (CS cx Δ' d 2).card) 1 (M ^ 17 * Ysum cx Δ' d) := by
      rw [forCost_le', forCost_le']; have := Nat.mul_le_mul_right (M ^ 17 * Ysum cx Δ' d + 1 + 9) hpre; omega
    have h3 := fcG hM (le_refl (k ^ (CS cx Δ' d 2).card)) hK1 (S := 1) (by norm_num) hY1
      (le_refl (M ^ 17 * Ysum cx Δ' d))
    rw [hX]; exact h1.trans (h2.trans h3)
  simp only [Nat.reduceAdd] at a5
  have c0 := mo hM p1 (show 7 ≤ 18 by norm_num) hX1
  have c1 := mo hM a1 (show 6 ≤ 18 by norm_num) hX1
  have c2 := mo hM a2 (show 6 ≤ 18 by norm_num) hX1
  have c3 := mo hM a3 (show 6 ≤ 18 by norm_num) hX1
  have c4 := mo hM a4 (show 6 ≤ 18 by norm_num) hX1
  have c5 := mo hM a5 (show 11 ≤ 18 by norm_num) hX1
  have c6 := mo hM a6 (show 9 ≤ 18 by norm_num) hX1
  have c7 := mo hM a7 (show 4 ≤ 18 by norm_num) hX1
  have hB := bigY hM (M := M) hX1 (j := 18) (by norm_num)
  have hMX : M ≤ M ^ 18 * X := by
    have := mo hM (show M ≤ M ^ 1 * 1 by simp) (show 1 ≤ 18 by norm_num) hX1; exact this
  have hmain : MAINc cx Δ' C D ≤ M ^ 19 * X := by
    unfold MAINc; rw [← hd]; exact sumk hM (k := 12) (by omega) (by norm_num)
  have hB19 := bigY hM (M := M) hX1 (j := 19) (by norm_num)
  have hMX19 : M ≤ M ^ 19 * X := mo hM hMX (show 18 ≤ 19 by norm_num) le_rfl
  have hpro : proCost cx.L ≤ 8 * M := by unfold proCost; omega
  have hem : emCost 1 = 23 := by decide
  exact sumk hM (k := 11) (by omega) (by norm_num)

end

end KColoringFaster.ZB
end

open Classical
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.ZD
  KColoringFaster.RAM KColoringFaster.TB KColoringFaster.ZB CongruencyTU

theorem zb_width (cx : Cx) (Δ' d Cn D b : ℕ) (hDΔ : Δ' < D) (hLb : cx.L ≤ b)
    (hW : cx.W = (b + 8) * 2 ^ 55 + 4 * b * b + 200 * b + (200 + Cn + D)) :
    Room cx Cn D ∧ Δ' < 2 ^ cx.W ∧ TB0 cx Δ' d (pre cx Δ' d (CS cx Δ' d 2).card) < 2 ^ cx.W ∧
      growL proPre (2 ^ (b + 8)) < 2 ^ cx.W := by
  set L := cx.L with hL
  set E := 4 * L ^ 2 + 64 * L + 64 with hE
  have hLL : L * L ≤ b * b := Nat.mul_le_mul hLb hLb
  have hpow : ∀ a c, a ≤ c → 2 ^ a ≤ 2 ^ c := fun a c h => Nat.pow_le_pow_right (by norm_num) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Room
    rw [← hL, ← hE]
    have h1 : Cn + D + 4 < 2 ^ (Cn + D + 4) := Nat.lt_two_pow_self
    calc (Cn + D + 4) * 2 ^ E < 2 ^ (Cn + D + 4) * 2 ^ E :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (Cn + D + 4 + E) := by rw [← pow_add]
      _ ≤ 2 ^ cx.W := hpow _ _ (by rw [hW, hE]; nlinarith)
  · calc Δ' < D := hDΔ
      _ < 2 ^ D := Nat.lt_two_pow_self
      _ ≤ 2 ^ cx.W := hpow _ _ (by rw [hW]; omega)
  · unfold TB0
    have hZ := cx.Z_eq
    have h1 : pre cx Δ' d (CS cx Δ' d 2).card ≤ 2 ^ E :=
      ((pre_le cx Δ' d _ le_rfl).trans (LpowL_lt cx).le)
    have h2 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have h3 : 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card) ≤ 2 ^ L :=
      hpow _ _ (by have := card01 cx Δ' d; have := cx.n_le_L; omega)
    have h4 : pre cx Δ' d (CS cx Δ' d 2).card * L * 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card) ≤
        2 ^ (E + L + L) := by
      have e : 2 ^ (E + L + L) = 2 ^ E * 2 ^ L * 2 ^ L := by rw [pow_add, pow_add]
      rw [e]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have h5 : 81 * L + 80 < 2 ^ (81 * L + 80) := Nat.lt_two_pow_self
    set F := E + L + 81 * L + 80 with hF
    have h6 : 2 ^ (E + L + L) ≤ 2 ^ F := hpow _ _ (by omega)
    have h7 : 2 ^ (81 * L + 80) ≤ 2 ^ F := hpow _ _ (by omega)
    have h8 : 2 ^ (F + 1) ≤ 2 ^ cx.W := hpow _ _ (by rw [hW, hF, hE]; nlinarith)
    rw [pow_succ] at h8
    rw [← hL]; omega
  · have h := growL_le_pow proPre (2 ^ (b + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by rw [hW]; omega))

theorem solution (k : ℕ) (hk : 1 ≤ k) (α Δ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hΔ : 0 < Δ) :
    ∃ C : ℝ, C < 2 ∧
      RandDecides encList ListInstance.n (fun I => MaxListLE k I ∧ IsBoundedGraph α Δ I.G)
        ListColorable (fun I => C ^ I.n) (expErr 1) zeroErr := by
  obtain ⟨Cn, hCn⟩ := exists_C k (max ⌊Δ⌋₊ 1)
  refine ⟨2 * (1 - (1 / 2 : ℝ) ^ (max ⌊Δ⌋₊ 1 + 1)) ^ (α / (((max ⌊Δ⌋₊ 1 : ℕ) + 1) * Dval (max ⌊Δ⌋₊ 1) Cn)),
    base_lt_two _ Cn α hα, ?_⟩
  set Δ' := max ⌊Δ⌋₊ 1 with hΔ'
  set D := Dval Δ' Cn with hD
  have hDΔ : Δ' < D := by
    rw [hD]; unfold Dval
    calc Δ' < 4 ^ Δ' := Nat.lt_pow_self (by norm_num)
      _ ≤ 4 ^ (Δ' * (Cn * Δ' + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℕ, p = (Polynomial.C 8 * Polynomial.X + Polynomial.C (128 + D)) ^ 20 :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℕ, q = (Polynomial.X + 8) * Polynomial.C (2 ^ 55) +
      Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 200 * Polynomial.X +
      Polynomial.C (200 + Cn + D) := ⟨_, rfl⟩
  refine ⟨(mainP (PS.st (MAIN Δ' Cn D)).code).compile 0, p, q, fun I hI => ?_⟩
  obtain ⟨hkI, hBI⟩ := hI
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize (encList I) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (b + 8) * 2 ^ 55 + 4 * b * b + 200 * b + (200 + Cn + D) := ⟨_, rfl⟩
  set cx : Cx := ⟨I, W⟩ with hcx
  have hLb : cx.L ≤ b := by rw [hb]; exact length_le_bitSize _
  set d := dB cx Δ' Cn D with hd
  obtain ⟨hRm, hΔW, hbW, hgrow⟩ := zb_width cx Δ' d Cn D b hDΔ hLb hW
  let Good : List ℤ → Prop := (· = [if ListColorable I then 1 else 0])
  have hans : (if ∃ t < pre cx Δ' d (CS cx Δ' d 2).card, condf cx Δ' d (ZZ cx Δ' d) t then (1 : ℤ) else 0) =
      if ListColorable I then 1 else 0 := by
    have e := decide_iff cx Δ' d
    by_cases hLC : ListColorable I
    · rw [if_pos (e.1 hLC), if_pos hLC]
    · rw [if_neg (fun h => hLC (e.2 h)), if_neg hLC]
  have hS : PSHT W (PS.st (MAIN Δ' Cn D)) (PreS (encList I))
      (fun σ => ∃ out : List ℤ, out.length ≤ 1 ∧ PostS W out σ) (goodPot W Good) (fun _ => (1 : ℝ)) 0
      (MAINc cx Δ' Cn D) := by
    apply PSHT.st _ (goodPot_inv16 W Good) (Inv16.const 1)
    intro σ0 hσ0
    refine (main_ht cx Δ' Cn D hRm hΔW (ZZ cx Δ' d) (fun t0 _ p _ _ => ztab_ZZ cx Δ' d t0 p) hbW σ0 hσ0).mono
      (fun σ h => h) (fun σ h => ⟨⟨_, by simp, h⟩, ?_⟩) le_rfl
    unfold goodPot
    rw [if_pos ⟨_, h, by show _ = _; rw [hans]⟩]

  set M := 8 * b + (128 + D) with hMd
  have hM : 128 ≤ M := by omega
  have hLM : cx.L ≤ M := by omega
  have hcost := MAINc_le cx Δ' hM hLM Cn D k (by omega) hk (pre_le_pow cx Δ' d k hkI)
  have hreal := kY_le cx k hk α Δ hα hkI hBI Cn hCn
  have hBB : M ^ 20 * (k ^ (CS cx Δ' d 2).card * Ysum cx Δ' d) ≤
      budget p (encList I) ((2 * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ (α / (((Δ' : ℕ) + 1) * Dval Δ' Cn))) ^ I.n) := by
    have hpe : p.eval (bitSize (encList I)) = M ^ 20 := by
      rw [hp, hMd, ← hb]
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    unfold budget
    rw [hpe]
    have h1 := Nat.le_ceil (((M ^ 20 : ℕ) : ℝ) *
      (2 * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ (α / (((Δ' : ℕ) + 1) * Dval Δ' Cn))) ^ I.n)
    have h2 : ((M ^ 20 * (k ^ (CS cx Δ' d 2).card * Ysum cx Δ' d) : ℕ) : ℝ) ≤ ((M ^ 20 : ℕ) : ℝ) *
        (2 * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ (α / (((Δ' : ℕ) + 1) * Dval Δ' Cn))) ^ I.n := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hreal (by positivity)
    exact_mod_cast h2.trans h1
  have hIW : bitSize (encList I) ≤ W := by rw [← hb, hW]; omega
  have hqW : W ≤ q.eval (bitSize (encList I)) := by
    rw [hq, ← hb, hW]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    exact le_of_eq (by ring)
  have hx : 1 ≤ (encList I).length := by have := cx.L_ge; exact le_trans (by omega) this
  have htop := top_PT (PS.st (MAIN Δ' Cn D)) (encList I) W 0 _ 1 _ Good 1 q hx (by rw [← hb]; exact hgrow) hS
    (hcost.trans hBB) (Nat.zero_le _) hIW hqW
  refine ⟨htop.1, fun hY => ?_, fun hN => ?_⟩
  · have hG : Good = (· = [1]) := by funext l; simp [Good, hY]
    rw [← hG]
    have : 0 ≤ expErr 1 I.n := (Real.exp_pos _).le
    linarith [htop.2]
  · have hG : Good = (· = [0]) := by funext l; simp [Good, hN]
    rw [← hG]
    simp only [zeroErr, sub_zero]
    exact htop.2
