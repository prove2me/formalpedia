-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cells_lab
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:41:15.635376+00:00
-- url     : https://prove2.me/submissions/75fc3442-229e-4fa7-acca-ec1e4a828463

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

open MedType

def HPok (a b : MedType) : Bool :=
  [(LA1, LA1), (LA1, LA2), (LA1, LA5), (LA1, LA7), (LA2, LA7), (LA3, LA3), (LA3, LA4), (LA3, LA6),
   (LA4, LA7), (LA5, LA3), (LA5, LA4), (LA5, LA6), (LA6, LA1), (LA6, LA5), (LA7, LA1), (LA7, LA2),
   (LA7, LA5), (LA7, LA7)].contains (a, b)

def VPok (a b : MedType) : Bool :=
  [(LA1, LA1), (LA1, LA2), (LA1, LA4), (LA1, LA5), (LA2, LA7), (LA3, LA3), (LA3, LA7), (LA4, LA7),
   (LA5, LA1), (LA5, LA2), (LA5, LA4), (LA5, LA5), (LA6, LA3), (LA6, LA6), (LA6, LA7), (LA7, LA3),
   (LA7, LA6), (LA7, LA7)].contains (a, b)

theorem hpair (I : AbsInst) (u1 u2 : ℕ) (h2 : 2 ≤ u1) :
    HPok (I.mtype u1 u2) (I.mtype (u1 - 1) u2) = true := by
  have e1 : u2 ≠ u1 ∨ I.Cp u2 = I.Cp u1 := by by_cases h : u2 = u1 <;> simp [h]
  have e2 : u2 ≠ u1 - 1 ∨ I.Cp u2 = I.Cp (u1 - 1) := by by_cases h : u2 = u1 - 1 <;> simp [h]
  have e3 : u2 ≠ u1 - 1 - 1 ∨ I.Cp u2 = I.Cp (u1 - 1 - 1) := by by_cases h : u2 = u1 - 1 - 1 <;> simp [h]
  have e4 : I.Cp u2 ≠ u1 ∨ I.Cp (I.Cp u2) = I.Cp u1 := by by_cases h : I.Cp u2 = u1 <;> simp [h]
  have e5 : I.Cp u2 ≠ u1 - 1 ∨ I.Cp (I.Cp u2) = I.Cp (u1 - 1) := by
    by_cases h : I.Cp u2 = u1 - 1 <;> simp [h]
  have e6 : u2 ≠ u1 ∨ I.Cp (I.Cp u2) = I.Cp (I.Cp u1) := by by_cases h : u2 = u1 <;> simp [h]
  have e7 : u2 ≠ u1 - 1 ∨ I.Cp (I.Cp u2) = I.Cp (I.Cp (u1 - 1)) := by
    by_cases h : u2 = u1 - 1 <;> simp [h]
  unfold AbsInst.mtype
  split_ifs <;> (try simp only [AbsInst.ob, AbsInst.bl] at *) <;> first | decide | (exfalso; omega)

theorem vpair (I : AbsInst) (u1 u2 : ℕ) (h1 : 1 ≤ u2) :
    VPok (I.mtype u1 u2) (I.mtype u1 (u2 + 1)) = true := by
  have e1 : u2 ≠ u1 ∨ I.Cp u2 = I.Cp u1 := by by_cases h : u2 = u1 <;> simp [h]
  have e2 : u2 ≠ u1 - 1 ∨ I.Cp u2 = I.Cp (u1 - 1) := by by_cases h : u2 = u1 - 1 <;> simp [h]
  have e3 : u2 + 1 ≠ u1 ∨ I.Cp (u2 + 1) = I.Cp u1 := by by_cases h : u2 + 1 = u1 <;> simp [h]
  have e3' : u2 + 1 ≠ u1 - 1 ∨ I.Cp (u2 + 1) = I.Cp (u1 - 1) := by
    by_cases h : u2 + 1 = u1 - 1 <;> simp [h]
  have e4 : I.Cp u2 ≠ u1 ∨ I.Cp (I.Cp u2) = I.Cp u1 := by by_cases h : I.Cp u2 = u1 <;> simp [h]
  have e5 : I.Cp (u2 + 1) ≠ u1 ∨ I.Cp (I.Cp (u2 + 1)) = I.Cp u1 := by
    by_cases h : I.Cp (u2 + 1) = u1 <;> simp [h]
  have e6 : u2 ≠ u1 ∨ I.Cp (I.Cp u2) = I.Cp (I.Cp u1) := by by_cases h : u2 = u1 <;> simp [h]
  have e7 : u2 + 1 ≠ u1 ∨ I.Cp (I.Cp (u2 + 1)) = I.Cp (I.Cp u1) := by
    by_cases h : u2 + 1 = u1 <;> simp [h]
  unfold AbsInst.mtype
  split_ifs <;> (try simp only [AbsInst.ob, AbsInst.bl] at *) <;> first | decide | (exfalso; omega)

theorem U_two (I : AbsInst) (hI : I.Valid) : 2 ≤ I.U := by
  have h1 : 1 ≤ I.U := by unfold AbsInst.U; exact Nat.one_le_two_pow
  have := hI.C_mem 1 le_rfl h1
  have := hI.C_one
  omega

theorem Cp_le (I : AbsInst) (hI : I.Valid) (u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ I.U) :
    u ≤ I.Cp u ∧ I.Cp u ≤ I.U := by
  have := hI.C_mem u h1 h2
  unfold AbsInst.Cp; split_ifs <;> omega

theorem mt_left (I : AbsInst) (hI : I.Valid) (u2 : ℕ) (h1 : 1 ≤ u2) (h2 : u2 ≤ I.U) :
    I.mtype I.U u2 = .LA7 := by
  have hU := U_two I hI
  have a := Cp_le I hI I.U (by omega) le_rfl
  have b := Cp_le I hI u2 h1 h2
  have e4 : I.Cp u2 ≠ I.U ∨ I.Cp (I.Cp u2) = I.Cp I.U := by
    by_cases h : I.Cp u2 = I.U <;> simp [h]
  unfold AbsInst.mtype
  split_ifs <;> (try simp only [AbsInst.ob, AbsInst.bl] at *) <;> first | rfl | (exfalso; omega)

theorem mt_top (I : AbsInst) (hI : I.Valid) (u1 : ℕ) (h1 : 1 ≤ u1) (h2 : u1 ≤ I.U) :
    I.mtype u1 I.U = .LA7 := by
  have hU := U_two I hI
  have a := Cp_le I hI I.U (by omega) le_rfl
  have e : u1 ≠ I.U ∨ I.Cp u1 = I.Cp I.U := by by_cases h : u1 = I.U <;> simp [h]
  unfold AbsInst.mtype
  split_ifs <;> (try simp only [AbsInst.ob, AbsInst.bl] at *) <;> first | rfl | (exfalso; omega)

theorem mt_11 (I : AbsInst) (hI : I.Valid) : I.mtype 1 1 = .LA2 ∨ I.mtype 1 1 = .LA4 := by
  have := hI.C_one
  unfold AbsInst.mtype AbsInst.ob AbsInst.Cp
  split_ifs <;> simp_all <;> omega

theorem mt_1b (I : AbsInst) (u2 : ℕ) (h : 2 ≤ u2) : I.mtype 1 u2 = .LA7 := by
  unfold AbsInst.mtype; split_ifs <;> first | rfl | omega

theorem mt_LA2 (I : AbsInst) (u1 u2 : ℕ) (h : I.mtype u1 u2 = .LA2) : u1 = u2 ∧ I.SolIter u1 := by
  have c1 : I.Cp u1 ≤ I.Cp (I.Cp u1) := by
    unfold AbsInst.Cp; split_ifs <;> omega
  unfold AbsInst.mtype at h
  split_ifs at h with h1 h2 h3 <;> simp_all [AbsInst.SolIter, AbsInst.ob, AbsInst.bl] <;> omega

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

open MedType

abbrev St := ℤ × ℤ × ℤ

def xm (I : AbsInst) (i : ℤ) : ℤ := if (I.c : ℤ) + 2 - 4 * I.U ≤ i ∧ i ≤ I.c + 2 then 1 else 0
def xl (I : AbsInst) (i : ℤ) : ℤ :=
  if (I.c : ℤ) + 2 - 4 * I.U ≤ i ∧ i ≤ I.c + 2 then
    (i - (I.c + 2 - 4 * I.U)) - 4 * min ((i - (I.c + 2 - 4 * I.U)) / 4) (I.U - 1) else 0
def xo (I : AbsInst) (i : ℤ) : ℤ := max (-5) (min 5 (i - I.c))
def ym (I : AbsInst) (j : ℤ) : ℤ := if (I.c : ℤ) + 2 ≤ j ∧ j ≤ I.c + 2 + 4 * I.U then 1 else 0
def yl (I : AbsInst) (j : ℤ) : ℤ :=
  if (I.c : ℤ) + 2 ≤ j ∧ j ≤ I.c + 2 + 4 * I.U then
    (j - (I.c + 2)) - 4 * (min ((j - (I.c + 2)) / 4) (I.U - 1) + 1 - 1) else 0
def yo (I : AbsInst) (j : ℤ) : ℤ := max (-5) (min 8 (j - I.c))
def u1f (I : AbsInst) (i : ℤ) : ℕ := ((I.U : ℤ) - min ((i - (I.c + 2 - 4 * I.U)) / 4) (I.U - 1)).toNat
def u2f (I : AbsInst) (j : ℤ) : ℕ := (min ((j - (I.c + 2)) / 4) (I.U - 1) + 1).toNat

def xst (I : AbsInst) (i : ℤ) : St := (xm I i, xl I i, xo I i)
def yst (I : AbsInst) (j : ℤ) : St := (ym I j, yl I j, yo I j)

def labM (x y : St) (mt : MedType) : Colour × Arrow :=
  if x.1 = 1 ∧ y.1 = 1 then tget (medTmpl mt) x.2.1 y.2.1
  else if -3 ≤ x.2.2 ∧ x.2.2 ≤ 2 ∧ -3 ≤ y.2.2 ∧ y.2.2 ≤ 6 then tget tLAX2 (x.2.2 + 3) (y.2.2 + 3)
  else if x.2.2 < -3 ∧ y.2.2 = -1 then kD
  else if x.2.2 < -3 ∧ y.2.2 = 0 then oR
  else if x.2.2 < -3 ∧ y.2.2 = 1 then oU
  else if y.2.2 < -3 ∧ x.2.2 = -1 then kD
  else if y.2.2 < -3 ∧ x.2.2 = 0 then gR
  else if y.2.2 < -3 ∧ x.2.2 = 1 then gU
  else kL

theorem labA_eq (I : AbsInst) (i j : ℤ) :
    I.labA i j = labM (xst I i) (yst I j) (I.mtype (u1f I i) (u2f I j)) := by
  unfold AbsInst.labA labM xst yst
  dsimp only
  have hX : (i - I.c ≤ -5 ∧ xo I i = -5) ∨ (-5 ≤ i - I.c ∧ i - I.c ≤ 5 ∧ xo I i = i - I.c) ∨
      (5 ≤ i - I.c ∧ xo I i = 5) := by
    simp only [xo, max_def, min_def]; split_ifs <;> omega
  have hY : (j - I.c ≤ -5 ∧ yo I j = -5) ∨ (-5 ≤ j - I.c ∧ j - I.c ≤ 8 ∧ yo I j = j - I.c) ∨
      (8 ≤ j - I.c ∧ yo I j = 8) := by
    simp only [yo, max_def, min_def]; split_ifs <;> omega
  generalize xo I i = X at *
  generalize yo I j = Y at *
  by_cases h1 : (I.c : ℤ) + 2 - 4 * I.U ≤ i ∧ i ≤ I.c + 2 ∧ I.c + 2 ≤ j ∧ j ≤ I.c + 2 + 4 * I.U
  · have hx : xm I i = 1 := by unfold xm; rw [if_pos ⟨h1.1, h1.2.1⟩]
    have hy : ym I j = 1 := by unfold ym; rw [if_pos ⟨h1.2.2.1, h1.2.2.2⟩]
    rw [if_pos h1, if_pos ⟨hx, hy⟩]
    simp only [xl, yl, u1f, u2f, if_pos (show (I.c : ℤ) + 2 - 4 * I.U ≤ i ∧ i ≤ I.c + 2 from ⟨h1.1, h1.2.1⟩),
      if_pos (show (I.c : ℤ) + 2 ≤ j ∧ j ≤ I.c + 2 + 4 * I.U from ⟨h1.2.2.1, h1.2.2.2⟩)]
  have hn : ¬ (xm I i = 1 ∧ ym I j = 1) := by
    unfold xm ym; split_ifs <;> simp_all <;> omega
  rw [if_neg h1, if_neg hn]
  refine ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun h => ?_) (fun _ => ?_)
  · congr 1 <;> omega
  refine if_congr (by constructor <;> intro h <;> omega) rfl ?_
  refine if_congr (by constructor <;> intro h <;> omega) rfl ?_
  refine if_congr (by constructor <;> intro h <;> omega) rfl ?_
  refine if_congr (by constructor <;> intro h <;> omega) rfl ?_
  refine if_congr (by constructor <;> intro h <;> omega) rfl ?_
  exact if_congr (by constructor <;> intro h <;> omega) rfl rfl

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

def PFX1 (a : St) : Prop :=
  (-5 ≤ a.2.2 ∧ a.2.2 ≤ 5) ∧ (a.1 = 0 ∨ a.1 = 1) ∧ (a.1 = 0 → a.2.1 = 0) ∧
  (-4 ≤ a.2.2 → a.2.2 ≤ 2 → a.1 = 1) ∧ (3 ≤ a.2.2 → a.1 = 0) ∧
  (a.1 = 1 → -4 ≤ a.2.2 → a.2.2 = 2 → a.2.1 = 4) ∧
  (a.1 = 1 → -4 ≤ a.2.2 → a.2.2 ≠ 2 → a.2.1 = (a.2.2 + 2) % 4) ∧
  (a.1 = 1 → a.2.2 = -5 → 0 ≤ a.2.1 ∧ a.2.1 ≤ 3)

def PFX (a b : St) : Prop :=
  PFX1 a ∧ PFX1 b ∧ (b.2.2 = max (-5) (min 5 (a.2.2 + 1)) ∨ (a.2.2 = -5 ∧ b.2.2 = -5)) ∧
  (a.1 = 1 → b.1 = 1 → (b.2.1 = a.2.1 + 1 ∧ a.2.1 ≤ 3) ∨ (a.2.1 = 3 ∧ b.2.1 = 0)) ∧
  (a.1 = 0 → b.1 = 1 → b.2.1 = 0 ∧ b.2.2 = -5) ∧ (a.1 = 1 → b.1 = 0 → a.2.2 = 2)

def PFY1 (a : St) : Prop :=
  (-5 ≤ a.2.2 ∧ a.2.2 ≤ 8) ∧ (a.1 = 0 ∨ a.1 = 1) ∧ (a.1 = 0 → a.2.1 = 0) ∧
  (a.1 = 1 → 2 ≤ a.2.2) ∧ (2 ≤ a.2.2 → a.2.2 ≤ 7 → a.1 = 1) ∧
  (a.1 = 1 → a.2.2 ≤ 7 → a.2.1 = (a.2.2 - 2) % 4) ∧
  (a.1 = 1 → a.2.2 = 8 → 0 ≤ a.2.1 ∧ a.2.1 ≤ 4) ∧ (a.2.1 = 4 → a.1 = 1 ∧ a.2.2 = 8)

def PFY (a b : St) : Prop :=
  PFY1 a ∧ PFY1 b ∧ (b.2.2 = max (-5) (min 8 (a.2.2 + 1)) ∨ (a.2.2 = -5 ∧ b.2.2 = -5)) ∧
  (a.1 = 1 → b.1 = 1 → (b.2.1 = a.2.1 + 1 ∧ a.2.1 ≤ 3) ∨ (a.2.1 = 3 ∧ b.2.1 = 0)) ∧
  (a.1 = 0 → b.1 = 1 → b.2.1 = 0 ∧ b.2.2 = 2) ∧ (a.1 = 1 → b.1 = 0 → a.2.1 = 4 ∧ a.2.2 = 8)

theorem cK (I : AbsInst) : (I.c : ℤ) = 8 * I.U ∧ (I.K : ℤ) = 16 * I.U := by
  unfold AbsInst.c AbsInst.K; push_cast; omega

theorem xfacts (I : AbsInst) (hU : 2 ≤ I.U) (i : ℤ) (h0 : 0 ≤ i) (hK : i + 1 ≤ I.K) :
    PFX (xst I i) (xst I (i + 1)) := by
  obtain ⟨hc, hk⟩ := cK I
  have hU' : (2 : ℤ) ≤ I.U := by exact_mod_cast hU
  unfold PFX PFX1 xst xm xl xo
  dsimp only
  split_ifs <;> omega

theorem yfacts (I : AbsInst) (hU : 2 ≤ I.U) (j : ℤ) (h0 : 0 ≤ j) (hK : j + 1 ≤ I.K) :
    PFY (yst I j) (yst I (j + 1)) := by
  obtain ⟨hc, hk⟩ := cK I
  have hU' : (2 : ℤ) ≤ I.U := by exact_mod_cast hU
  unfold PFY PFY1 yst ym yl yo
  dsimp only
  split_ifs <;> omega

theorem xu (I : AbsInst) (hU : 2 ≤ I.U) (i : ℤ) (h0 : 0 ≤ i) (hK : i + 1 ≤ I.K) :
    (xm I i = 1 → 1 ≤ u1f I i ∧ u1f I i ≤ I.U) ∧
    (xm I (i + 1) = 1 → 1 ≤ u1f I (i + 1) ∧ u1f I (i + 1) ≤ I.U) ∧
    (xm I i = 1 → -2 ≤ xo I i → u1f I i = 1) ∧
    (xm I (i + 1) = 1 → -2 ≤ xo I (i + 1) → u1f I (i + 1) = 1) ∧
    (xm I i = 1 → xm I (i + 1) = 1 → xl I (i + 1) ≠ 0 → u1f I (i + 1) = u1f I i) ∧
    (xm I i = 1 → xm I (i + 1) = 1 → xl I (i + 1) = 0 → u1f I i = u1f I (i + 1) + 1) ∧
    (xm I i = 0 → xm I (i + 1) = 1 → u1f I (i + 1) = I.U) := by
  obtain ⟨hc, hk⟩ := cK I
  have hU' : (2 : ℤ) ≤ I.U := by exact_mod_cast hU
  unfold xm xl xo u1f
  split_ifs <;> omega

theorem yu (I : AbsInst) (hU : 2 ≤ I.U) (j : ℤ) (h0 : 0 ≤ j) (hK : j + 1 ≤ I.K) :
    (ym I j = 1 → 1 ≤ u2f I j ∧ u2f I j ≤ I.U) ∧
    (ym I (j + 1) = 1 → 1 ≤ u2f I (j + 1) ∧ u2f I (j + 1) ≤ I.U) ∧
    (ym I j = 1 → 2 ≤ yo I j → yo I j ≤ 5 → u2f I j = 1) ∧
    (ym I (j + 1) = 1 → 2 ≤ yo I (j + 1) → yo I (j + 1) ≤ 5 → u2f I (j + 1) = 1) ∧
    (ym I j = 1 → 6 ≤ yo I j → 2 ≤ u2f I j) ∧
    (ym I (j + 1) = 1 → 6 ≤ yo I (j + 1) → 2 ≤ u2f I (j + 1)) ∧
    (ym I j = 1 → yl I j = 4 → u2f I j = I.U) ∧
    (ym I (j + 1) = 1 → yl I (j + 1) = 4 → u2f I (j + 1) = I.U) ∧
    (ym I j = 1 → ym I (j + 1) = 1 → yl I (j + 1) ≠ 0 → u2f I (j + 1) = u2f I j) ∧
    (ym I j = 1 → ym I (j + 1) = 1 → yl I (j + 1) = 0 → u2f I (j + 1) = u2f I j + 1) := by
  obtain ⟨hc, hk⟩ := cK I
  have hU' : (2 : ℤ) ≤ I.U := by exact_mod_cast hU
  unfold ym yl yo u2f
  split_ifs <;> omega

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

open MedType

def XL : List (St × St) := [
  ((0, 0, -5), (0, 0, -5)),
  ((0, 0, -5), (1, 0, -5)),
  ((0, 0, 3), (0, 0, 4)),
  ((0, 0, 4), (0, 0, 5)),
  ((0, 0, 5), (0, 0, 5)),
  ((1, 0, -5), (1, 1, -5)),
  ((1, 0, -2), (1, 1, -1)),
  ((1, 1, -5), (1, 2, -5)),
  ((1, 1, -5), (1, 2, -4)),
  ((1, 1, -1), (1, 2, 0)),
  ((1, 2, -5), (1, 3, -5)),
  ((1, 2, -4), (1, 3, -3)),
  ((1, 2, 0), (1, 3, 1)),
  ((1, 3, -5), (1, 0, -5)),
  ((1, 3, -3), (1, 0, -2)),
  ((1, 3, 1), (1, 4, 2)),
  ((1, 4, 2), (0, 0, 3))]

def YL : List (St × St) := [
  ((0, 0, -5), (0, 0, -5)),
  ((0, 0, -5), (0, 0, -4)),
  ((0, 0, -4), (0, 0, -3)),
  ((0, 0, -3), (0, 0, -2)),
  ((0, 0, -2), (0, 0, -1)),
  ((0, 0, -1), (0, 0, 0)),
  ((0, 0, 0), (0, 0, 1)),
  ((0, 0, 1), (1, 0, 2)),
  ((0, 0, 8), (0, 0, 8)),
  ((1, 0, 2), (1, 1, 3)),
  ((1, 0, 6), (1, 1, 7)),
  ((1, 0, 8), (1, 1, 8)),
  ((1, 1, 3), (1, 2, 4)),
  ((1, 1, 7), (1, 2, 8)),
  ((1, 1, 8), (1, 2, 8)),
  ((1, 2, 4), (1, 3, 5)),
  ((1, 2, 8), (1, 3, 8)),
  ((1, 3, 5), (1, 0, 6)),
  ((1, 3, 8), (1, 0, 8)),
  ((1, 3, 8), (1, 4, 8)),
  ((1, 4, 8), (0, 0, 8))]

def decX (k : Fin 110) : St := ((k : ℤ) / 55, ((k : ℤ) % 55) / 11, (k : ℤ) % 11 - 5)
def decY (k : Fin 140) : St := ((k : ℤ) / 70, ((k : ℤ) % 70) / 14, (k : ℤ) % 14 - 5)

instance (a : St) : Decidable (PFX1 a) := by unfold PFX1; infer_instance
instance (a : St) : Decidable (PFY1 a) := by unfold PFY1; infer_instance
instance (a b : St) : Decidable (PFX a b) := by unfold PFX; infer_instance
instance (a b : St) : Decidable (PFY a b) := by unfold PFY; infer_instance

theorem xmem : ∀ a b : Fin 110, PFX (decX a) (decX b) → (decX a, decX b) ∈ XL := by decide +kernel
theorem ymem : ∀ a b : Fin 140, PFY (decY a) (decY b) → (decY a, decY b) ∈ YL := by decide +kernel

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

open MedType

def allMT : List MedType := [LA1, LA2, LA3, LA4, LA5, LA6, LA7]
def inMb (x y : St) : Bool := x.1 == 1 && y.1 == 1
def candU (x y : St) : List MedType :=
  if !(inMb x y) then [LA7] else if y.2.1 == 4 then [LA7]
  else if decide (-2 ≤ x.2.2) && decide (2 ≤ y.2.2) && decide (y.2.2 ≤ 5) then [LA2, LA4]
  else if decide (-2 ≤ x.2.2) && decide (6 ≤ y.2.2) then [LA7] else allMT
def nxt (a b : St) : Bool := a.1 == 1 && b.1 == 1 && b.2.1 == 0
def hOK (xa xb y : St) (A B : MedType) : Bool :=
  if inMb xb y then (if inMb xa y then (if nxt xa xb then HPok A B else B == A) else B == LA7) else true
def vOK (x ya yb : St) (A C : MedType) : Bool :=
  if inMb x yb && inMb x ya then (if nxt ya yb then VPok A C else C == A) else true
def bOK (xa xb ya : St) (A B : MedType) : Bool := hOK xa xb ya A B
def cOK (xa ya yb : St) (A C : MedType) : Bool := vOK xa ya yb A C
def dOK (xa xb ya yb : St) (B C D : MedType) : Bool := hOK xa xb yb C D && vOK xb ya yb B D
def swc (p : Colour × Arrow) : Colour × Arrow := (p.1.swap, p.2)
def isReg (xa ya : St) (A : MedType) : Bool :=
  inMb xa ya && decide (xa.2.1 ≤ 3) && decide (ya.2.1 ≤ 3) && A == LA2
def rfl' (xb : St) : List Bool := if xb.1 == 0 && xb.2.2 == 5 then [false, true] else [false]
def tfl' (yb : St) : List Bool := if yb.1 == 0 && yb.2.2 == 8 then [false, true] else [false]
def winOK (xa xb ya yb : St) (A B C D : MedType) : Bool :=
  isReg xa ya A ||
  (((rfl' xb).all fun R => (tfl' yb).all fun T =>
     labCheck (labM xa ya A) (labM xa yb C) (labM xb ya B) (labM xb yb D) false R false T) &&
   labCheck (swc (labM xb yb D)) (swc (labM xb ya B)) (swc (labM xa yb C)) (swc (labM xa ya A))
     false false false false)

def bigCheck : Bool :=
  XL.all fun p => YL.all fun q => (candU p.1 q.1).all fun A =>
    ((candU p.2 q.1).filter (bOK p.1 p.2 q.1 A)).all fun B =>
    ((candU p.1 q.2).filter (cOK p.1 q.1 q.2 A)).all fun C =>
    ((candU p.2 q.2).filter (dOK p.1 p.2 q.1 q.2 B C)).all fun D =>
      winOK p.1 p.2 q.1 q.2 A B C D

theorem bigCheck_ok : bigCheck = true := by decide +kernel

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

open MedType

def eff (x y : St) (mt : MedType) : MedType := if inMb x y then mt else LA7
def E (I : AbsInst) (i j : ℤ) : MedType := eff (xst I i) (yst I j) (I.mtype (u1f I i) (u2f I j))

theorem labM_eff (x y : St) (mt : MedType) : labM x y mt = labM x y (eff x y mt) := by
  unfold eff inMb labM
  by_cases h : x.1 = 1 ∧ y.1 = 1
  · simp [h]
  · have : (x.1 == 1 && y.1 == 1) = false := by
      by_cases h1 : x.1 = 1 <;> simp_all
    simp only [this, Bool.false_eq_true, if_false]; rw [if_neg h, if_neg h]

theorem labA_E (I : AbsInst) (i j : ℤ) : I.labA i j = labM (xst I i) (yst I j) (E I i j) := by
  rw [labA_eq, labM_eff]; rfl

theorem xu1 (I : AbsInst) (hU : 2 ≤ I.U) (i : ℤ) (h0 : 0 ≤ i) (hK : i ≤ I.K) :
    (xm I i = 1 → 1 ≤ u1f I i ∧ u1f I i ≤ I.U ∧ (-2 ≤ xo I i → u1f I i = 1)) ∧
    (xm I i = 0 ∨ xm I i = 1) := by
  obtain ⟨hc, hk⟩ := cK I
  have hU' : (2 : ℤ) ≤ I.U := by exact_mod_cast hU
  unfold xm xo u1f
  split_ifs <;> omega

theorem yu1 (I : AbsInst) (hU : 2 ≤ I.U) (j : ℤ) (h0 : 0 ≤ j) (hK : j ≤ I.K) :
    (ym I j = 1 → 1 ≤ u2f I j ∧ u2f I j ≤ I.U ∧ (2 ≤ yo I j → yo I j ≤ 5 → u2f I j = 1) ∧
      (6 ≤ yo I j → 2 ≤ u2f I j) ∧ (yl I j = 4 → u2f I j = I.U)) ∧
    (ym I j = 0 ∨ ym I j = 1) := by
  obtain ⟨hc, hk⟩ := cK I
  have hU' : (2 : ℤ) ≤ I.U := by exact_mod_cast hU
  unfold ym yl yo u2f
  split_ifs <;> omega

theorem mem_all (m : MedType) : m ∈ allMT := by cases m <;> decide

theorem cand (I : AbsInst) (hI : I.Valid) (i j : ℤ) (hi0 : 0 ≤ i) (hiK : i ≤ I.K)
    (hj0 : 0 ≤ j) (hjK : j ≤ I.K) : E I i j ∈ candU (xst I i) (yst I j) := by
  have hU := U_two I hI
  obtain ⟨hx, -⟩ := xu1 I hU i hi0 hiK
  obtain ⟨hy, -⟩ := yu1 I hU j hj0 hjK
  unfold E eff candU inMb
  simp only [xst, yst]
  by_cases hm : xm I i = 1 ∧ ym I j = 1
  · obtain ⟨a1, a2, a3⟩ := hx hm.1
    obtain ⟨b1, b2, b3, b4, b5⟩ := hy hm.2
    simp only [hm, beq_self_eq_true, Bool.and_self, Bool.not_true, if_true, Bool.false_eq_true,
      if_false]
    by_cases h4 : yl I j = 4
    · simp [h4, b5 h4, mt_top I hI _ a1 a2]
    simp only [beq_iff_eq, h4, if_false, decide_eq_true_eq, Bool.and_eq_true]
    by_cases c1 : -2 ≤ xo I i ∧ 2 ≤ yo I j ∧ yo I j ≤ 5
    · rw [if_pos (by simp [c1.1, c1.2.1, c1.2.2]), a3 c1.1, b3 c1.2.1 c1.2.2]
      rcases mt_11 I hI with h | h <;> simp [h]
    rw [if_neg (by intro h; exact c1 ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩)]
    by_cases c2 : -2 ≤ xo I i ∧ 6 ≤ yo I j
    · rw [if_pos (by simp [c2.1, c2.2]), a3 c2.1, mt_1b I _ (b4 c2.2)]; simp
    rw [if_neg (by intro h; exact c2 ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩)]; exact mem_all _
  · have : (xm I i == 1 && ym I j == 1) = false := by
      by_cases h1 : xm I i = 1 <;> simp_all
    simp [this]

theorem hstep (I : AbsInst) (hI : I.Valid) (i j : ℤ) (hi0 : 0 ≤ i) (hiK : i + 1 ≤ I.K)
    (hj0 : 0 ≤ j) (hjK : j ≤ I.K) :
    hOK (xst I i) (xst I (i + 1)) (yst I j) (E I i j) (E I (i + 1) j) = true := by
  have hU := U_two I hI
  obtain ⟨-, -, -, -, s1, s2, s3⟩ := xu I hU i hi0 hiK
  obtain ⟨hxa, ma⟩ := xu1 I hU i hi0 (by omega)
  obtain ⟨hxb, mb⟩ := xu1 I hU (i + 1) (by omega) hiK
  obtain ⟨hy, my⟩ := yu1 I hU j hj0 hjK
  unfold hOK E eff inMb nxt
  simp only [xst, yst]
  by_cases hb : xm I (i + 1) = 1 ∧ ym I j = 1
  · obtain ⟨b1, b2, -⟩ := hxb hb.1
    obtain ⟨y1, y2, -⟩ := hy hb.2
    by_cases ha : xm I i = 1
    · obtain ⟨a1, a2, -⟩ := hxa ha
      simp only [ha, hb.1, hb.2, beq_self_eq_true, Bool.and_self, if_true]
      by_cases hn : xl I (i + 1) = 0
      · simp only [hn, beq_self_eq_true, Bool.and_self, if_true]
        rw [s2 ha hb.1 hn]
        have := hpair I (u1f I (i + 1) + 1) (u2f I j) (by omega)
        simpa using this
      · simp [hn, s1 ha hb.1 hn]
    · have ha0 : xm I i = 0 := by omega
      rw [s3 ha0 hb.1]
      simp [ha0, hb.1, hb.2, mt_left I hI _ y1 y2]
  · have : (xm I (i + 1) == 1 && ym I j == 1) = false := by
      by_cases h1 : xm I (i + 1) = 1 <;> simp_all
    simp only [this, Bool.false_eq_true, if_false]

theorem vstep (I : AbsInst) (hI : I.Valid) (i j : ℤ) (hi0 : 0 ≤ i) (hiK : i ≤ I.K)
    (hj0 : 0 ≤ j) (hjK : j + 1 ≤ I.K) :
    vOK (xst I i) (yst I j) (yst I (j + 1)) (E I i j) (E I i (j + 1)) = true := by
  have hU := U_two I hI
  obtain ⟨-, -, -, -, -, -, -, -, t1, t2⟩ := yu I hU j hj0 hjK
  obtain ⟨hx, mx⟩ := xu1 I hU i hi0 hiK
  obtain ⟨hya, mya⟩ := yu1 I hU j hj0 (by omega)
  unfold vOK E eff inMb nxt
  simp only [xst, yst]
  by_cases h : xm I i = 1 ∧ ym I (j + 1) = 1 ∧ ym I j = 1
  · obtain ⟨y1, y2, -⟩ := hya h.2.2
    simp only [h.1, h.2.1, h.2.2, beq_self_eq_true, Bool.and_self, if_true]
    by_cases hn : yl I (j + 1) = 0
    · simp only [hn, beq_self_eq_true, Bool.and_self, if_true]
      rw [t2 h.2.2 h.2.1 hn]; exact vpair I _ _ y1
    · simp [hn, t1 h.2.2 h.2.1 hn]
  · have : ((xm I i == 1 && ym I (j + 1) == 1) && (xm I i == 1 && ym I j == 1)) = false := by
      by_cases h1 : xm I i = 1 <;> by_cases h2 : ym I j = 1 <;> simp_all
    simp only [this, Bool.false_eq_true, if_false]

theorem encX (a : St) (h : PFX1 a) : ∃ k : Fin 110, decX k = a := by
  obtain ⟨x, y, z⟩ := a
  simp only [PFX1] at h
  refine ⟨⟨(55 * x + 11 * y + z + 5).toNat, by omega⟩, ?_⟩
  have e : (((55 * x + 11 * y + z + 5).toNat : ℕ) : ℤ) = 55 * x + 11 * y + z + 5 := by omega
  have hy : 0 ≤ y ∧ y ≤ 4 := by omega
  have e1 : (55 * x + 11 * y + z + 5) % 55 = 11 * y + z + 5 := by omega
  have e2 : (55 * x + 11 * y + z + 5) / 55 = x := by omega
  simp only [decX, Fin.val_mk, e, e1, e2, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;> omega

theorem encY (a : St) (h : PFY1 a) : ∃ k : Fin 140, decY k = a := by
  obtain ⟨x, y, z⟩ := a
  simp only [PFY1] at h
  refine ⟨⟨(70 * x + 14 * y + z + 5).toNat, by omega⟩, ?_⟩
  have e : (((70 * x + 14 * y + z + 5).toNat : ℕ) : ℤ) = 70 * x + 14 * y + z + 5 := by omega
  have hy : 0 ≤ y ∧ y ≤ 4 := by omega
  have e1 : (70 * x + 14 * y + z + 5) % 70 = 14 * y + z + 5 := by omega
  have e2 : (70 * x + 14 * y + z + 5) / 70 = x := by omega
  simp only [decY, Fin.val_mk, e, e1, e2, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;> omega

theorem xpair (a b : St) (h : PFX a b) : (a, b) ∈ XL := by
  obtain ⟨k1, rfl⟩ := encX a h.1
  obtain ⟨k2, rfl⟩ := encX b h.2.1
  exact xmem k1 k2 h

theorem ypair (a b : St) (h : PFY a b) : (a, b) ∈ YL := by
  obtain ⟨k1, rfl⟩ := encY a h.1
  obtain ⟨k2, rfl⟩ := encY b h.2.1
  exact ymem k1 k2 h

theorem winA (I : AbsInst) (hI : I.Valid) (i j : ℤ) (hi0 : 0 ≤ i) (hiK : i + 1 ≤ I.K)
    (hj0 : 0 ≤ j) (hjK : j + 1 ≤ I.K) :
    winOK (xst I i) (xst I (i + 1)) (yst I j) (yst I (j + 1))
      (E I i j) (E I (i + 1) j) (E I i (j + 1)) (E I (i + 1) (j + 1)) = true := by
  have hU := U_two I hI
  have h0 : XL.all (fun p => YL.all fun q => (candU p.1 q.1).all fun A =>
      ((candU p.2 q.1).filter (bOK p.1 p.2 q.1 A)).all fun B =>
      ((candU p.1 q.2).filter (cOK p.1 q.1 q.2 A)).all fun C =>
      ((candU p.2 q.2).filter (dOK p.1 p.2 q.1 q.2 B C)).all fun D =>
        winOK p.1 p.2 q.1 q.2 A B C D) = true := bigCheck_ok
  have h1 := List.all_eq_true.mp h0 _ (xpair _ _ (xfacts I hU i hi0 hiK))
  have h2 := List.all_eq_true.mp h1 _ (ypair _ _ (yfacts I hU j hj0 hjK))
  have h3 := List.all_eq_true.mp h2 _ (cand I hI i j hi0 (by omega) hj0 (by omega))
  have h4 := List.all_eq_true.mp h3 _ (List.mem_filter.mpr
    ⟨cand I hI (i + 1) j (by omega) hiK hj0 (by omega), hstep I hI i j hi0 hiK hj0 (by omega)⟩)
  have h5 := List.all_eq_true.mp h4 _ (List.mem_filter.mpr
    ⟨cand I hI i (j + 1) hi0 (by omega) (by omega) hjK, vstep I hI i j hi0 (by omega) hj0 hjK⟩)
  have hd : dOK (xst I i) (xst I (i + 1)) (yst I j) (yst I (j + 1)) (E I (i + 1) j) (E I i (j + 1))
      (E I (i + 1) (j + 1)) = true := by
    unfold dOK
    rw [hstep I hI i (j + 1) hi0 hiK (by omega) hjK, vstep I hI (i + 1) j (by omega) hiK hj0 hjK]
    rfl
  exact List.all_eq_true.mp h5 _ (List.mem_filter.mpr
    ⟨cand I hI (i + 1) (j + 1) (by omega) hiK (by omega) hjK, hd⟩)

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

open MedType

theorem coord_split (V K : ℕ) (hK : 0 < K) (b : ℕ) (hb : b < V) (i : ℤ) (hi0 : 0 ≤ i)
    (hi : i < K ∨ (i = K ∧ b + 1 = V)) :
    max 0 (min ((V * K : ℕ) : ℤ) ((b : ℤ) * K + i)) = (b : ℤ) * K + i ∧
    min (((b : ℤ) * K + i) / (K : ℤ)) ((V : ℤ) - 1) = b := by
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hbV : (b : ℤ) + 1 ≤ V := by exact_mod_cast hb
  have hle : (b : ℤ) * K + i ≤ ((V * K : ℕ) : ℤ) := by
    push_cast
    rcases hi with h | ⟨h, _⟩ <;> nlinarith
  constructor
  · rw [min_eq_right hle, max_eq_right (by positivity)]
  · rcases hi with h | ⟨h, hV⟩
    · have : ((b : ℤ) * K + i) / K = b := by
        rw [add_comm, Int.add_mul_ediv_right _ _ hKz.ne', Int.ediv_eq_zero_of_lt hi0 h, zero_add]
      rw [this]; omega
    · subst h
      have : ((b : ℤ) * K + K) / K = b + 1 := by
        rw [show (b : ℤ) * K + K = (b + 1) * K by ring, Int.mul_ediv_cancel _ hKz.ne']
      rw [this]; omega

theorem gridPt_LA (I : AbsInst) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V) (i j : ℤ)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i < I.K ∨ (i = I.K ∧ bx + 1 = I.V))
    (hj : j < I.K ∨ (j = I.K ∧ by' + 1 = I.V)) (ht : I.bigType (bx + 1) (by' + 1) = .LA)
    (X Y : ℤ) (hX : X = bx * I.K + i) (hY : Y = by' * I.K + j) :
    I.gridPt X Y = I.labA i j := by
  subst hX hY
  have hK : 0 < I.K := by unfold AbsInst.K AbsInst.U; positivity
  obtain ⟨hx1, hx2⟩ := coord_split I.V I.K hK bx hbx i hi0 hi
  obtain ⟨hy1, hy2⟩ := coord_split I.V I.K hK by' hby j hj0 hj
  unfold AbsInst.gridPt
  simp only [AbsInst.N] at *
  rw [hx1, hy1] at *
  simp only [hx2, hy2, add_sub_cancel_left]
  have e1 : ((bx : ℤ) + 1).toNat = bx + 1 := by omega
  have e2 : ((by' : ℤ) + 1).toNat = by' + 1 := by omega
  rw [e1, e2, ht]

theorem gridPt_LB (I : AbsInst) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V) (i j : ℤ)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i < I.K ∨ (i = I.K ∧ bx + 1 = I.V))
    (hj : j < I.K ∨ (j = I.K ∧ by' + 1 = I.V)) (ht : I.bigType (bx + 1) (by' + 1) = .LB)
    (X Y a b : ℤ) (hX : X = bx * I.K + i) (hY : Y = by' * I.K + j) (ha : a = I.K - i)
    (hb : b = I.K - j) :
    I.gridPt X Y = swc (I.labA a b) := by
  subst hX hY ha hb
  have hK : 0 < I.K := by unfold AbsInst.K AbsInst.U; positivity
  obtain ⟨hx1, hx2⟩ := coord_split I.V I.K hK bx hbx i hi0 hi
  obtain ⟨hy1, hy2⟩ := coord_split I.V I.K hK by' hby j hj0 hj
  unfold AbsInst.gridPt
  simp only [AbsInst.N] at *
  rw [hx1, hy1] at *
  simp only [hx2, hy2, add_sub_cancel_left]
  have e1 : ((bx : ℤ) + 1).toNat = bx + 1 := by omega
  have e2 : ((by' : ℤ) + 1).toNat = by' + 1 := by omega
  rw [e1, e2, ht]; rfl

theorem bt_diag (I : AbsInst) (x y : ℕ) (h : I.bigType x y = .LA ∨ I.bigType x y = .LB) :
    x = y := by
  by_contra hxy
  unfold AbsInst.bigType at h
  rw [if_neg hxy] at h
  split_ifs at h <;> simp at h

theorem bt_v (I : AbsInst) (hI : I.Valid) (v : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ I.V)
    (h : I.bigType v v = .LA ∨ I.bigType v v = .LB) :
    2 ≤ v ∧ (I.bigType v v = .LB → v < I.V) := by
  have s := hI.S_mem v h1 h2
  have sp : I.Sp v ≤ I.V := by unfold AbsInst.Sp; split_ifs <;> omega
  unfold AbsInst.bigType at h ⊢
  simp only [if_true] at h ⊢
  split_ifs at h ⊢ <;> simp_all <;> omega

theorem xstK (I : AbsInst) : xst I I.K = (0, 0, 5) := by
  obtain ⟨hc, hk⟩ := cK I
  have : (1 : ℤ) ≤ I.U := by unfold AbsInst.U; exact_mod_cast Nat.one_le_two_pow
  unfold xst xm xl xo
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

theorem ystK (I : AbsInst) : yst I I.K = (0, 0, 8) := by
  obtain ⟨hc, hk⟩ := cK I
  have : (1 : ℤ) ≤ I.U := by unfold AbsInst.U; exact_mod_cast Nat.one_le_two_pow
  unfold yst ym yl yo
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

theorem rmem (I : AbsInst) (i : ℤ) (R : Bool) (h : R = true → i + 1 = I.K) :
    R ∈ rfl' (xst I (i + 1)) := by
  cases R
  · unfold rfl'; split <;> simp
  · rw [h rfl, xstK]; decide

theorem tmem (I : AbsInst) (j : ℤ) (T : Bool) (h : T = true → j + 1 = I.K) :
    T ∈ tfl' (yst I (j + 1)) := by
  cases T
  · unfold tfl'; split <;> simp
  · rw [h rfl, ystK]; decide

theorem regA (I : AbsInst) (a b : ℤ) (h : isReg (xst I a) (yst I b) (E I a b) = true) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ I.U ∧ I.SolIter u ∧
      (I.c : ℤ) + 2 - 4 * u ≤ a ∧ a + 1 ≤ (I.c : ℤ) + 2 - 4 * u + 4 ∧
      (I.c : ℤ) + 2 + 4 * ((u : ℤ) - 1) ≤ b ∧ b + 1 ≤ (I.c : ℤ) + 2 + 4 * ((u : ℤ) - 1) + 4 := by
  unfold isReg E eff at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hin, hl1⟩, hl2⟩, hA⟩ := h
  rw [if_pos hin] at hA
  have hl1' : xl I a ≤ 3 := of_decide_eq_true hl1
  have hl2' : yl I b ≤ 3 := of_decide_eq_true hl2
  have hxy : xm I a = 1 ∧ ym I b = 1 := by simpa [inMb, xst, yst] using hin
  obtain ⟨hx, hy⟩ := hxy
  obtain ⟨e, hs⟩ := mt_LA2 I _ _ hA
  refine ⟨u1f I a, ?_, ?_, hs, ?_⟩
  all_goals
    have e' := e
    revert e' hx hy hl1' hl2'
    unfold xm ym xl yl u1f u2f
    have hU : (1 : ℤ) ≤ I.U := by unfold AbsInst.U; exact_mod_cast Nat.one_le_two_pow
    split_ifs <;> intros <;> omega

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22


namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace LBk

open MedType

theorem main (I : AbsInst) (hI : I.Valid) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V)
    (i j : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i + 1 < I.K ∨ (i + 1 = I.K ∧ bx + 1 = I.V)) (hj : j + 1 < I.K ∨ (j + 1 = I.K ∧ by' + 1 = I.V))
    (ht : I.bigType (bx + 1) (by' + 1) = .LA ∨ I.bigType (bx + 1) (by' + 1) = .LB)
    (hR : ¬ I.CellInRegion (bx * I.K + i) (by' * I.K + j)) :
    labCheck (I.gridPt (bx * I.K + i) (by' * I.K + j)) (I.gridPt (bx * I.K + i) (by' * I.K + j + 1))
      (I.gridPt (bx * I.K + i + 1) (by' * I.K + j)) (I.gridPt (bx * I.K + i + 1) (by' * I.K + j + 1))
      (decide (bx * I.K + i = 0)) (decide (bx * I.K + i + 1 = I.N)) (decide (by' * I.K + j = 0))
      (decide (by' * I.K + j + 1 = I.N)) = true := by
  have hbb := bt_diag I _ _ ht
  have hb : by' = bx := by omega
  subst hb
  obtain ⟨hv2, hvLB⟩ := bt_v I hI (by' + 1) (by omega) (by omega) ht
  obtain ⟨hc, hk⟩ := cK I
  have hU := U_two I hI
  have hUz : (2 : ℤ) ≤ I.U := by exact_mod_cast hU
  have hN : (I.N : ℤ) = I.V * I.K := by unfold AbsInst.N; push_cast; ring
  have hb1 : (1 : ℤ) ≤ by' := by exact_mod_cast (show 1 ≤ by' by omega)
  have hbK : (I.K : ℤ) ≤ by' * I.K := by nlinarith
  have hbV : (by' : ℤ) + 1 ≤ I.V := by exact_mod_cast hbx
  have hVK : (by' : ℤ) * I.K + I.K ≤ I.V * I.K := by nlinarith
  have hiK : i + 1 ≤ I.K := by omega
  have hjK : j + 1 ≤ I.K := by omega
  have ev : (((by' + 1 : ℕ) : ℤ) - 1) * I.K = by' * I.K := by push_cast; ring
  have f1 : decide ((by' : ℤ) * I.K + i = 0) = false := by simp; omega
  have f3 : decide ((by' : ℤ) * I.K + j = 0) = false := by simp; omega
  generalize hPK : (by' : ℤ) * I.K = P at *
  generalize hQ : (I.V : ℤ) * I.K = Q at *
  rcases ht with ht | ht
  · -- type LA
    have hW := winA I hI i j hi0 hiK hj0 hjK
    unfold winOK at hW
    have hnr : isReg (xst I i) (yst I j) (E I i j) = false := by
      by_contra hc'
      obtain ⟨u, u1, u2, hs, r1, r2, r3, r4⟩ := regA I i j (by simpa using hc')
      apply hR; right; left
      refine ⟨by' + 1, u, by omega, by omega, u1, u2, hs, ht, ?_, ?_, ?_, ?_⟩ <;> rw [ev] <;> omega
    rw [hnr, Bool.false_or, Bool.and_eq_true] at hW
    have hLA := hW.1
    rw [gridPt_LA I by' by' hbx hbx i j hi0 hj0 (by omega) (by omega) ht _ _ (by omega) (by omega),
      gridPt_LA I by' by' hbx hbx i (j + 1) hi0 (by omega) (by omega) (by omega) ht _ _ (by omega)
        (by omega),
      gridPt_LA I by' by' hbx hbx (i + 1) j (by omega) hj0 (by omega) (by omega) ht _ _ (by omega)
        (by omega),
      gridPt_LA I by' by' hbx hbx (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) ht _ _
        (by omega) (by omega)]
    simp only [labA_E, f1, f3]
    refine List.all_eq_true.mp (List.all_eq_true.mp hLA _ (rmem I i _ ?_)) _ (tmem I j _ ?_)
    · intro h; have := of_decide_eq_true h; omega
    · intro h; have := of_decide_eq_true h; omega
  · -- type LB
    have hlt := hvLB ht
    have hbV2 : (by' : ℤ) + 2 ≤ I.V := by exact_mod_cast (show by' + 2 ≤ I.V by omega)
    have hVK2 : P + 2 * I.K ≤ Q := by rw [← hPK, ← hQ]; nlinarith
    have f2 : decide (P + i + 1 = (I.N : ℤ)) = false := by simp; omega
    have f4 : decide (P + j + 1 = (I.N : ℤ)) = false := by simp; omega
    have hW := winA I hI (I.K - 1 - i) (I.K - 1 - j) (by omega) (by omega) (by omega) (by omega)
    unfold winOK at hW
    have hnr : isReg (xst I (I.K - 1 - i)) (yst I (I.K - 1 - j)) (E I (I.K - 1 - i) (I.K - 1 - j))
        = false := by
      by_contra hc'
      obtain ⟨u, u1, u2, hs, r1, r2, r3, r4⟩ := regA I _ _ (by simpa using hc')
      apply hR; right; right
      refine ⟨by' + 1, u, by omega, by omega, u1, u2, hs, ht, ?_, ?_, ?_, ?_⟩ <;> rw [ev] <;> omega
    rw [hnr, Bool.false_or, Bool.and_eq_true] at hW
    have hLB := hW.2
    rw [gridPt_LB I by' by' hbx hbx i j hi0 hj0 (by omega) (by omega) ht _ _ (I.K - 1 - i + 1)
        (I.K - 1 - j + 1) (by omega) (by omega) (by omega) (by omega),
      gridPt_LB I by' by' hbx hbx i (j + 1) hi0 (by omega) (by omega) (by omega) ht _ _
        (I.K - 1 - i + 1) (I.K - 1 - j) (by omega) (by omega) (by omega) (by omega),
      gridPt_LB I by' by' hbx hbx (i + 1) j (by omega) hj0 (by omega) (by omega) ht _ _
        (I.K - 1 - i) (I.K - 1 - j + 1) (by omega) (by omega) (by omega) (by omega),
      gridPt_LB I by' by' hbx hbx (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) ht _ _
        (I.K - 1 - i) (I.K - 1 - j) (by omega) (by omega) (by omega) (by omega)]
    simp only [labA_E, f1, f2, f3, f4]
    exact hLB

end LBk
end NetworkEquilibriumCLS.LinearNash.FGHS22

open NetworkEquilibriumCLS.LinearNash.FGHS22 in
theorem solution (I : AbsInst) (hI : I.Valid) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V)
    (i j : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i + 1 < I.K ∨ (i + 1 = I.K ∧ bx + 1 = I.V)) (hj : j + 1 < I.K ∨ (j + 1 = I.K ∧ by' + 1 = I.V))
    (ht : I.bigType (bx + 1) (by' + 1) = .LA ∨ I.bigType (bx + 1) (by' + 1) = .LB)
    (hR : ¬ I.CellInRegion (bx * I.K + i) (by' * I.K + j)) :
    labCheck (I.gridPt (bx * I.K + i) (by' * I.K + j)) (I.gridPt (bx * I.K + i) (by' * I.K + j + 1))
      (I.gridPt (bx * I.K + i + 1) (by' * I.K + j)) (I.gridPt (bx * I.K + i + 1) (by' * I.K + j + 1))
      (decide (bx * I.K + i = 0)) (decide (bx * I.K + i + 1 = I.N)) (decide (by' * I.K + j = 0))
      (decide (by' * I.K + j + 1 = I.N)) = true :=
  LBk.main I hI bx by' hbx hby i j hi0 hj0 hi hj ht hR

