-- Prove2me | solution 1 for CityLyu.hvzk
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:22.796278+00:00
-- url     : https://prove2.me/submissions/1eba401d-a29d-44e6-a271-f390f6a9c7c5

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

namespace CityLyuSol
open Finset CityLyu

theorem mem_box {m : ℕ} {b : ℤ} {y : Fin m → ℤ} : y ∈ CityLyu.box m b ↔ InBox b y := by
  simp only [CityLyu.box, Fintype.mem_piFinset, Finset.mem_Icc, InBox, abs_le]

theorem card_box (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : ((CityLyu.box m b).card : ℚ) = (2 * (b : ℚ) + 1) ^ m := by
  simp only [CityLyu.box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h : ((b + 1 - -b).toNat : ℤ) = 2 * b + 1 := by
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  have h2 : (((b + 1 - -b).toNat : ℕ) : ℚ) = 2 * (b : ℚ) + 1 := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this ⊢
    simpa using this
  push_cast
  rw [h2]

theorem card_box_pos (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : (0 : ℚ) < ((CityLyu.box m b).card : ℚ) := by
  rw [card_box m b hb]
  have : (0 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  positivity

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

theorem red_add (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a + b) = red q a + red q b := by
  funext i; simp [red]

theorem red_sub (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a - b) = red q a - red q b := by
  funext i; simp [red]

theorem red_mulVec {m k : ℕ} (q : ℕ) (S : Matrix (Fin m) (Fin k) ℤ) (c : Fin k → ℤ) :
    red q (S.mulVec c) = (S.map (Int.cast : ℤ → ZMod q)).mulVec (red q c) := by
  funext i
  simp [red, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

theorem A_resp {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) :
    A.mulVec (red q (y + S.mulVec c)) = A.mulVec (red q y) + (pk A S).mulVec (red q c) := by
  rw [red_add, Matrix.mulVec_add, red_mulVec, Matrix.mulVec_mulVec, pk]

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

theorem accRate_pow (m B β : ℕ) (hβ : β ≤ B) :
    accRate B β ^ m = ((CityLyu.box m ((B : ℤ) - β)).card : ℚ) / ((CityLyu.box m (B : ℤ)).card : ℚ) := by
  have hβ'' : (β : ℤ) ≤ B := by exact_mod_cast hβ
  have hβ' : (0 : ℤ) ≤ (B : ℤ) - β := by linarith
  rw [card_box m _ hβ', card_box m _ (by positivity), accRate, div_pow]
  push_cast
  rfl

/-- Shifting by `v` with `‖v‖∞ ≤ β` is a bijection from the accepted part of the big box onto the
small box. -/
theorem shift_card (m : ℕ) (B β : ℤ) (v : Fin m → ℤ) (hv : InBox β v)
    (P : (Fin m → ℤ) → Prop) [DecidablePred P] :
    ((CityLyu.box m B).filter (fun y => InBox (B - β) (y + v) ∧ P (y + v))).card
      = ((CityLyu.box m (B - β)).filter P).card := by
  apply Finset.card_nbij' (fun y => y + v) (fun z => z - v)
  · intro y hy
    have hy := Finset.mem_coe.mp hy
    rw [Finset.mem_filter] at hy
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, mem_box]
    exact hy.2
  · intro z hz
    have hz := Finset.mem_coe.mp hz
    rw [Finset.mem_filter, mem_box] at hz
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, mem_box]
    simp only [sub_add_cancel]
    refine ⟨?_, hz.1, hz.2⟩
    intro i
    have a := abs_le.mp (hz.1 i)
    have b := abs_le.mp (hv i)
    simp only [Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · intro y _; simp
  · intro z _; simp

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

theorem zero_mem_chal (k κ : ℕ) : (0 : Fin k → ℤ) ∈ chal k κ := by
  simp [chal, Fintype.mem_piFinset]

theorem card_chal_pos (k κ : ℕ) : (0 : ℚ) < ((chal k κ).card : ℚ) := by
  have : 0 < (chal k κ).card := Finset.card_pos.mpr ⟨0, zero_mem_chal k κ⟩
  exact_mod_cast this

/-- `(y, c) ↦ (y + S c, c)` is a bijection from accepted runs onto `small box × chal`. -/
theorem shift_pair {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℤ) (κ : ℕ) (B β : ℤ) (hS : Masks S κ β)
    (P : (Fin m → ℤ) × (Fin k → ℤ) → Prop) [DecidablePred P] :
    ((CityLyu.box m B ×ˢ chal k κ).filter
        (fun yc => InBox (B - β) (yc.1 + S.mulVec yc.2) ∧ P (yc.1 + S.mulVec yc.2, yc.2))).card
      = ((CityLyu.box m (B - β) ×ˢ chal k κ).filter P).card := by
  apply Finset.card_nbij' (fun yc => (yc.1 + S.mulVec yc.2, yc.2))
    (fun zc => (zc.1 - S.mulVec zc.2, zc.2))
  · intro yc hyc
    have hyc := Finset.mem_coe.mp hyc
    rw [Finset.mem_filter, Finset.mem_product] at hyc
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, Finset.mem_product, mem_box]
    exact ⟨⟨hyc.2.1, hyc.1.2⟩, hyc.2.2⟩
  · intro zc hzc
    have hzc := Finset.mem_coe.mp hzc
    rw [Finset.mem_filter, Finset.mem_product, mem_box] at hzc
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, Finset.mem_product, mem_box]
    simp only [sub_add_cancel]
    refine ⟨⟨?_, hzc.1.2⟩, hzc.1.1, hzc.2⟩
    intro i
    have a := abs_le.mp (hzc.1.1 i)
    have b := abs_le.mp (hS zc.2 hzc.1.2 i)
    simp only [Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · intro yc _; simp
  · intro zc _; simp

theorem com_eq {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) :
    com A y = A.mulVec (red q (y + S.mulVec c)) - (pk A S).mulVec (red q c) := by
  rw [A_resp, com]; abel

end CityLyuSol

open Finset

theorem solution {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S : Matrix (Fin m) (Fin k) ℤ) (κ B β : ℕ) (hβ : β ≤ B) (hS : CityLyu.Masks S κ (β : ℤ)) :
    (∀ t : CityLyu.Transcript n m k q,
        CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
            (fun yc => CityLyu.honest A S ((B : ℤ) - β) yc.1 yc.2 = some t)
          = CityLyu.accRate B β ^ m *
            CityLyu.prob (CityLyu.box m ((B : ℤ) - β) ×ˢ CityLyu.chal k κ)
              (fun zc => CityLyu.sim A (CityLyu.pk A S) zc.1 zc.2 = t)) ∧
      CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
          (fun yc => CityLyu.honest A S ((B : ℤ) - β) yc.1 yc.2 = none)
        = 1 - CityLyu.accRate B β ^ m := by
  have hβ' : (0 : ℤ) ≤ (B : ℤ) - β := by omega
  have hNb := CityLyuSol.card_box_pos m (B : ℤ) (by positivity)
  have hNs := CityLyuSol.card_box_pos m ((B : ℤ) - β) hβ'
  have hC := CityLyuSol.card_chal_pos k κ
  have hon : ∀ (y : Fin m → ℤ) (c : Fin k → ℤ), CityLyu.honest A S ((B : ℤ) - β) y c
      = if CityLyu.InBox ((B : ℤ) - β) (y + S.mulVec c)
          then some (CityLyu.sim A (CityLyu.pk A S) (y + S.mulVec c) c) else none := by
    intro y c
    unfold CityLyu.honest CityLyu.sim CityLyu.resp
    rw [CityLyuSol.com_eq A S y c]
  constructor
  · intro t
    unfold CityLyu.prob
    have e1 : (CityLyu.box m B ×ˢ CityLyu.chal k κ).filter
          (fun yc => CityLyu.honest A S ((B : ℤ) - β) yc.1 yc.2 = some t)
        = (CityLyu.box m B ×ˢ CityLyu.chal k κ).filter
          (fun yc => CityLyu.InBox ((B : ℤ) - β) (yc.1 + S.mulVec yc.2) ∧
            CityLyu.sim A (CityLyu.pk A S) (yc.1 + S.mulVec yc.2, yc.2).1
              (yc.1 + S.mulVec yc.2, yc.2).2 = t) := by
      apply Finset.filter_congr
      intro yc _
      rw [hon]
      split_ifs with h
      · simp [h]
      · simp [h]
    rw [e1, CityLyuSol.shift_pair S κ (B : ℤ) (β : ℤ) hS
      (fun zc => CityLyu.sim A (CityLyu.pk A S) zc.1 zc.2 = t),
      CityLyuSol.accRate_pow m B β hβ, Finset.card_product, Finset.card_product]
    push_cast
    field_simp
  · unfold CityLyu.prob
    have e1 : (CityLyu.box m B ×ˢ CityLyu.chal k κ).filter
          (fun yc => CityLyu.honest A S ((B : ℤ) - β) yc.1 yc.2 = none)
        = (CityLyu.box m B ×ˢ CityLyu.chal k κ).filter
          (fun yc => ¬ (CityLyu.InBox ((B : ℤ) - β) (yc.1 + S.mulVec yc.2) ∧ True)) := by
      apply Finset.filter_congr
      intro yc _
      rw [hon]
      split_ifs with h
      · simp [h]
      · simp [h]
    have e2 := Finset.card_filter_add_card_filter_not
      (s := CityLyu.box m B ×ˢ CityLyu.chal k κ)
      (fun yc => CityLyu.InBox ((B : ℤ) - β) (yc.1 + S.mulVec yc.2) ∧ True)
    have e3 := CityLyuSol.shift_pair S κ (B : ℤ) (β : ℤ) hS (fun _ => True)
    rw [Finset.filter_true] at e3
    rw [e3] at e2
    rw [e1, CityLyuSol.accRate_pow m B β hβ]
    have e4 : (((CityLyu.box m B ×ˢ CityLyu.chal k κ).filter
          (fun yc => ¬ (CityLyu.InBox ((B : ℤ) - β) (yc.1 + S.mulVec yc.2) ∧ True))).card : ℚ)
        = ((CityLyu.box m B ×ˢ CityLyu.chal k κ).card : ℚ)
          - ((CityLyu.box m ((B : ℤ) - β) ×ˢ CityLyu.chal k κ).card : ℚ) := by
      rw [← e2]; push_cast; ring
    rw [e4, Finset.card_product, Finset.card_product]
    push_cast
    field_simp
