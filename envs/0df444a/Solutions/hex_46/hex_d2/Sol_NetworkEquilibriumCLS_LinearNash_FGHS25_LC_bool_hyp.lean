-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.LC.bool_hyp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:30.424128+00:00
-- url     : https://prove2.me/submissions/16a5baf1-4d93-41fc-ab85-9e024c599d8e

import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
set_option autoImplicit false

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem tlStep_length (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) :
    (tlStep π vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [tlStep]
  | cons g gs ih => simp [tlStep, ih]; omega

theorem tlStep_prefix (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) (i : ℕ) (hi : i < vals.length) :
    (tlStep π vals gs).getD i 0 = vals.getD i 0 := by
  induction gs generalizing vals with
  | nil => simp [tlStep]
  | cons g gs ih =>
    simp only [tlStep]
    rw [ih _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem tlStep_gate (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) (k : ℕ) (hk : k < gs.length)
    (hl : gs[k].l < vals.length + k) (hr : gs[k].r < vals.length + k) :
    (tlStep π vals gs).getD (vals.length + k) 0 =
      clip (gs[k].a * (tlStep π vals gs).getD gs[k].l 0 + gs[k].b * (tlStep π vals gs).getD gs[k].r 0 +
        gs[k].c + π (vals.length + k - 2)) := by
  induction gs generalizing vals k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero =>
      simp only [tlStep]
      simp only [List.getElem_cons_zero, Nat.add_zero] at hl hr ⊢
      rw [tlStep_prefix _ _ _ _ (by simp), tlStep_prefix _ _ _ _ (by simp; omega),
        tlStep_prefix _ _ _ _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_append_left hr]
    | succ k =>
      simp only [tlStep]
      simp only [List.getElem_cons_succ, List.length_cons] at hl hr hk ⊢
      have := ih (vals ++ [clip (g.a * vals.getD g.l 0 + g.b * vals.getD g.r 0 + g.c + π (vals.length - 2))])
        k (by omega) (by simp; omega) (by simp; omega)
      simp only [List.length_append, List.length_singleton] at this
      rw [show vals.length + (k + 1) = vals.length + 1 + k by omega]
      rw [this]

theorem tv_gate (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) (k : ℕ) (hk : k < gates.length)
    (hl : gates[k].l < k + 2) (hr : gates[k].r < k + 2) :
    tv gates π y (k + 2) = clip (gates[k].a * tv gates π y gates[k].l + gates[k].b * tv gates π y gates[k].r +
      gates[k].c + π k) := by
  have := tlStep_gate π [y 0, y 1] gates k hk (by simpa [Nat.add_comm] using hl) (by simpa [Nat.add_comm] using hr)
  simp only [List.length_cons, List.length_nil] at this
  unfold tv
  rw [show k + 2 = 0 + 1 + 1 + k by omega, this]
  simp only [show 0 + 1 + 1 + k - 2 = k by omega]

theorem tv_zero (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) : tv gates π y 0 = y 0 := by
  unfold tv; rw [tlStep_prefix _ _ _ _ (by simp)]; simp

theorem tv_one (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) : tv gates π y 1 = y 1 := by
  unfold tv; rw [tlStep_prefix _ _ _ _ (by simp)]; simp

theorem tlOutput_eq (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) :
    tlOutput gates π y = tv gates π y (gates.length + 1) := rfl

theorem clip_of (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : clip r = r := by
  unfold clip; rw [min_eq_right h1, max_eq_right h0]

theorem clip_lo (r : ℝ) (h : r ≤ 0) : clip r = 0 := by
  unfold clip; apply max_eq_left; exact le_trans (min_le_right _ _) h

theorem clip_hi (r : ℝ) (h : 1 ≤ r) : clip r = 1 := by
  unfold clip; rw [min_eq_left h]; norm_num

theorem clip_nonneg (r : ℝ) : 0 ≤ clip r := le_max_left _ _
theorem clip_le_one (r : ℝ) : clip r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
theorem clip_le_max (r : ℝ) : clip r ≤ max 0 r := max_le_max le_rfl (min_le_right _ _)
theorem clip_mono {r s : ℝ} (h : r ≤ s) : clip r ≤ clip s :=
  max_le_max le_rfl (min_le_min le_rfl h)
theorem le_clip (r : ℝ) (h : r ≤ 1) : r ≤ clip r := by
  unfold clip; rw [min_eq_right h]; exact le_max_right _ _

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC
theorem clip_eq' {r s : ℝ} (h : r = s) (h0 : 0 ≤ s) (h1 : s ≤ 1) : clip r = s := by
  rw [h]; exact clip_of s h0 h1
end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

open NetworkEquilibriumCLS.LinearNash

theorem XL_ge (n : ℕ) (hn : 1 ≤ n) : 2 ≤ XL n := by unfold XL; omega

theorem extGate_valid (n i si cb o : ℕ) (hi : i < 2) (hcb : 2 ≤ cb) :
    (extGate n i si cb o).l < cb + o ∧ (extGate n i si cb o).r < cb + o := by
  unfold extGate
  by_cases h0 : o = 0
  · subst h0; simp [mkG]; omega
  by_cases h1 : o = 1
  · subst h1; simp [mkG]; omega
  simp only [h0, h1, if_false]
  have hd := Nat.div_add_mod (o - 2) 6
  rcases (by omega : (o - 2) % 6 = 0 ∨ (o - 2) % 6 = 1 ∨ (o - 2) % 6 = 2 ∨ (o - 2) % 6 = 3 ∨
      (o - 2) % 6 = 4 ∨ (o - 2) % 6 = 5) with h | h | h | h | h | h <;>
    simp [h, mkG] <;> omega

theorem wireGate_valid (n s0 s1 base w : ℕ) (hb : 2 ≤ base) :
    (wireGate n s0 s1 base w).l < base + 2 * XL n + 1 + w ∧
    (wireGate n s0 s1 base w).r < base + 2 * XL n + 1 + w := by
  unfold wireGate XL
  split_ifs <;> simp [mkG] <;> omega

theorem boolGate_valid (wb k : ℕ) (g : ConstrSOSP.Gate) (hg : match g with
    | .andG i j => i < k ∧ j < k
    | .orG i j => i < k ∧ j < k
    | .notG i => i < k) :
    (boolGate wb g).l < wb + k ∧ (boolGate wb g).r < wb + k := by
  cases g <;> simp_all [boolGate, mkG]

theorem dataGate_valid (n m i wb rv db : ℕ) (B : ConstrSOSP.Circuit) (o : ℕ) (hrv : rv < db)
    (hwb : ∀ k, wb + B.outs.getD k 0 < db) (hdb : 2 ≤ db) :
    (dataGate n m i wb rv db B o).l < db + o ∧ (dataGate n m i wb rv db B o).r < db + o := by
  unfold dataGate
  by_cases h0 : o = 0
  · subst h0; simp [mkG]; omega
  by_cases h1 : o = 1
  · subst h1; simp [mkG]
  simp only [h0, h1, if_false]
  have hd := Nat.div_add_mod (o - 2) 3
  rcases (by omega : (o - 2) % 3 = 0 ∨ (o - 2) % 3 = 1 ∨ (o - 2) % 3 = 2) with h | h | h <;>
    simp [h, mkG]
  · have := hwb (((1 + 2 * i + (o - 2) / 3 % 2) * m + (o - 2) / 3 / 2))
    rw [List.getD_eq_getElem?_getD] at this; omega
  · have := hwb (((1 + 2 * i + (o - 2) / 3 % 2) * m + (o - 2) / 3 / 2))
    rw [List.getD_eq_getElem?_getD] at this; omega
  · omega

theorem outs_lt (B : ConstrSOSP.Circuit) (hB : B.WF) (k : ℕ) : B.outs.getD k 0 < B.n + B.gates.length ∨
    B.outs.getD k 0 = 0 := by
  rcases lt_or_ge k B.outs.length with h | h
  · left; rw [List.getD_eq_getElem _ _ h]; exact hB.2.2 _ (List.getElem_mem h)
  · right; rw [List.getD_eq_default _ _ h]

theorem pieceGate_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (base p : ℕ) (hp : p < m + 20)
    (hwb : ∀ k, base + W0 n + B.outs.getD k 0 < base + P0 n m B) (hX : 2 ≤ XL n) :
    (pieceGate n m Γ B base p).l < base + P0 n m B + p ∧
    (pieceGate n m Γ B base p).r < base + P0 n m B + p := by
  have hP0 : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hD0 : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hW0 : W0 n = 2 * XL n + 1 := rfl
  have hw := hwb (p - 1)
  rcases (by omega : p = 0 ∨ (1 ≤ p ∧ p ≤ m) ∨ p = m + 1 ∨ p = m + 2 ∨ p = m + 3 ∨ p = m + 4 ∨
    p = m + 5 ∨ p = m + 6 ∨ (m + 7 ≤ p ∧ p ≤ m + 10) ∨ p = m + 11 ∨ p = m + 12 ∨ p = m + 13 ∨
    p = m + 14 ∨ p = m + 15 ∨ p = m + 16 ∨ p = m + 17 ∨ p = m + 18 ∨ p = m + 19) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [pieceGate, if_pos, if_neg, mkG] <;> omega

theorem slotGate_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (σ o : ℕ) (ho : o < SL n m B) :
    (slotGate n m Γ B σ o).l < 2 + σ * SL n m B + o ∧ (slotGate n m Γ B σ o).r < 2 + σ * SL n m B + o := by
  have hX := XL_ge n hn
  unfold slotGate
  simp only
  generalize hb : 2 + σ * SL n m B = b
  have hb2 : 2 ≤ b := by omega
  have hSL : SL n m B = P0 n m B + m + 20 := rfl
  have hP0 : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hD0 : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hW0 : W0 n = 2 * XL n + 1 := rfl
  have hwb : ∀ k, b + W0 n + B.outs.getD k 0 < b + D0 n B := by
    intro k; rcases outs_lt B hB k with h | h <;> omega
  by_cases hE : o < 2 * XL n
  · simp only [hE, if_true]
    have hdm : o / XL n * XL n + o % XL n = o := Nat.div_add_mod' o (XL n)
    have hlt : o / XL n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have := extGate_valid n (o / XL n) (if o / XL n = 0 then σ % 2 else σ / 2) (b + o / XL n * XL n)
      (o % XL n) hlt (by omega)
    omega
  simp only [hE, if_false]
  by_cases hB0 : o = 2 * XL n
  · simp only [hB0, if_true, mkG]; omega
  simp only [hB0, if_false]
  by_cases hw : o < W0 n + B.n
  · simp only [hw, if_true]
    have := wireGate_valid n (σ % 2) (σ / 2) b (o - W0 n) hb2
    omega
  simp only [hw, if_false]
  by_cases hg : o < D0 n B
  · simp only [hg, if_true]
    have hk : o - W0 n - B.n < B.gates.length := by omega
    rw [List.getD_eq_getElem _ _ hk]
    have hv := hB.1 _ hk
    have := boolGate_valid (b + W0 n) (B.n + (o - W0 n - B.n)) _ hv
    omega
  simp only [hg, if_false]
  by_cases hd : o < P0 n m B
  · simp only [hd, if_true]
    have hdm : (o - D0 n B) / (6 * m + 2) * (6 * m + 2) + (o - D0 n B) % (6 * m + 2) = o - D0 n B :=
      Nat.div_add_mod' _ _
    have hlt : (o - D0 n B) / (6 * m + 2) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hi : (o - D0 n B) / (6 * m + 2) = 0 ∨ (o - D0 n B) / (6 * m + 2) = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt)
    have := dataGate_valid n m ((o - D0 n B) / (6 * m + 2)) (b + W0 n)
      (b + (o - D0 n B) / (6 * m + 2) * XL n + XL n - 1)
      (b + D0 n B + (o - D0 n B) / (6 * m + 2) * (6 * m + 2)) B ((o - D0 n B) % (6 * m + 2))
      (by rcases hi with h | h <;> simp only [h, zero_mul, one_mul, add_zero] <;> omega)
      (fun k => by have := hwb k; omega) (by omega)
    omega
  simp only [hd, if_false]
  have hp : o - P0 n m B < m + 20 := by omega
  have hwb' := hwb (o - P0 n m B - 1)
  have := pieceGate_valid n m Γ B b (o - P0 n m B) hp (fun k => by have := hwb k; omega) (by omega)
  omega

theorem finalGate_valid (L f : ℕ) (hL : 1 ≤ L) (hf : f < 6) :
    (finalGate L f).l < 2 + 4 * L + f ∧ (finalGate L f).r < 2 + 4 * L + f := by
  unfold finalGate
  have h1 : 1 * L ≤ 4 * L := by omega
  have h2 : 2 * L ≤ 4 * L := by omega
  have h3 : 3 * L ≤ 4 * L := by omega
  split_ifs <;> simp [mkG] <;> omega

theorem SL_pos (n m : ℕ) (B : ConstrSOSP.Circuit) : 1 ≤ SL n m B := by unfold SL; omega

theorem gateAt_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n) (k : ℕ)
    (hk : k < 4 * SL n m B + 6) :
    (gateAt n m Γ B k).l < k + 2 ∧ (gateAt n m Γ B k).r < k + 2 := by
  unfold gateAt
  have hL := SL_pos n m B
  split_ifs with h
  · have hdm : k / SL n m B * SL n m B + k % SL n m B = k := Nat.div_add_mod' _ _
    have := slotGate_valid n m Γ B hB hn hBn (k / SL n m B) (k % SL n m B) (Nat.mod_lt _ (by omega))
    have e : k / SL n m B * SL n m B = (k / SL n m B) * SL n m B := rfl
    constructor <;> nlinarith [this.1, this.2]
  · have := finalGate_valid (SL n m B) (k - 4 * SL n m B) hL (by omega)
    omega

theorem tlBuild_length (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) :
    (tlBuild n m Γ B).length = 4 * SL n m B + 6 := by simp [tlBuild]

theorem tlBuild_get (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (k : ℕ) (hk : k < (tlBuild n m Γ B).length) :
    (tlBuild n m Γ B)[k] = gateAt n m Γ B k := by simp [tlBuild]

theorem tlBuild_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n) :
    TLValid (tlBuild n m Γ B) := by
  refine ⟨?_, fun k hk => ?_⟩
  · intro h; have := congrArg List.length h; rw [tlBuild_length] at this; simp at this
  · rw [tlBuild_get]; rw [tlBuild_length] at hk; exact gateAt_valid n m Γ B hB hn hBn k hk

end NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem tv_slot (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (σ : ℕ) (hσ : σ < 4) (o : ℕ) (ho : o < SL n m B) :
    tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + o) =
      clip ((slotGate n m Γ B σ o).a * tv (tlBuild n m Γ B) π y (slotGate n m Γ B σ o).l +
        (slotGate n m Γ B σ o).b * tv (tlBuild n m Γ B) π y (slotGate n m Γ B σ o).r +
        (slotGate n m Γ B σ o).c + π (σ * SL n m B + o)) := by
  have hL := SL_pos n m B
  have hk : σ * SL n m B + o < (tlBuild n m Γ B).length := by
    rw [tlBuild_length]; nlinarith
  have hv := (tlBuild_valid n m Γ B hB hn hBn).2 _ hk
  have := tv_gate (tlBuild n m Γ B) π y _ hk hv.1 hv.2
  rw [tlBuild_get] at this
  have hg : gateAt n m Γ B (σ * SL n m B + o) = slotGate n m Γ B σ o := by
    unfold gateAt
    rw [if_pos (by nlinarith)]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt ho, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
  rw [hg] at this
  rw [show 2 + σ * SL n m B + o = σ * SL n m B + o + 2 by ring, this]

theorem tv_final (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (f : ℕ) (hf : f < 6) :
    tv (tlBuild n m Γ B) π y (2 + 4 * SL n m B + f) =
      clip ((finalGate (SL n m B) f).a * tv (tlBuild n m Γ B) π y (finalGate (SL n m B) f).l +
        (finalGate (SL n m B) f).b * tv (tlBuild n m Γ B) π y (finalGate (SL n m B) f).r +
        (finalGate (SL n m B) f).c + π (4 * SL n m B + f)) := by
  have hk : 4 * SL n m B + f < (tlBuild n m Γ B).length := by rw [tlBuild_length]; omega
  have hv := (tlBuild_valid n m Γ B hB hn hBn).2 _ hk
  have := tv_gate (tlBuild n m Γ B) π y _ hk hv.1 hv.2
  rw [tlBuild_get] at this
  have hg : gateAt n m Γ B (4 * SL n m B + f) = finalGate (SL n m B) f := by
    unfold gateAt; rw [if_neg (by omega)]; congr 1; omega
  rw [hg] at this
  rw [show 2 + 4 * SL n m B + f = 4 * SL n m B + f + 2 by ring, this]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem gM_inv (n : ℕ) (Z : ℝ) (h0 : 0 ≤ Z) (h1 : Z ≤ 2 ^ (n - 1)) (j : ℕ) (hj : j ≤ n - 1) :
    0 ≤ Z - gM n Z j ∧ Z - gM n Z j ≤ 2 ^ (n - 1 - j) := by
  induction j with
  | zero => simp [gM]; exact ⟨h0, h1⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have hw : (2 : ℝ) ^ (n - 1 - j) = 2 * 2 ^ (n - 1 - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    simp only [gM]
    split_ifs with h
    · push_cast; constructor <;> linarith
    · push_neg at h; constructor <;> linarith

theorem gM_succ (n : ℕ) (Z : ℝ) (j : ℕ) :
    gM n Z (j + 1) = gM n Z j + (if ((gM n Z j : ℕ) : ℝ) + 2 ^ (n - 1 - (j + 1)) ≤ Z then 1 else 0) *
      2 ^ (n - 1 - (j + 1)) := by
  simp only [gM]; split_ifs <;> simp

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem clip_ge_min (r : ℝ) (h : 0 ≤ r) : min 1 r ≤ clip r := by
  unfold clip; rw [max_eq_right (le_min (by norm_num) h)]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

section shapes
open FGHS25.TLB

theorem extGate_0 (n i si cb : ℕ) : extGate n i si cb 0 = mkG 0 0 0 0 (-1) := by simp [extGate]
theorem extGate_1 (n i si cb : ℕ) :
    extGate n i si cb 1 = mkG i i (NQ n / 2 ^ (n + 2)) 0 (1 / 4 + (1 - (si : ℚ)) / 2 ^ (n + 2)) := by
  simp [extGate]

theorem extGate_t (n i si cb j t : ℕ) (ht : t < 6) :
    extGate n i si cb (6 * j + 2 + t) =
      if t = 0 then mkG (cb + 6 * j + 1) (cb + 6 * j + 1) (KQ n) 0
        (-(KQ n * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1))))
      else if t = 1 then mkG (cb + 6 * j + 1) (cb + 6 * j + 1) (-KQ n) 0
        (KQ n * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1)) - 1)
      else if t = 2 then mkG (cb + 6 * j + 1) (cb + 6 * j + 1) (KQ n) 0
        (-(KQ n * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1))) - 2)
      else if t = 3 then mkG (cb + 6 * j + 3) (cb + 6 * j + 4) 1 1 0
      else if t = 4 then mkG (cb + 6 * j) (cb + 6 * j + 5) 2 (-1) (3 / 4)
      else mkG (cb + 6 * j + 1) (cb + 6 * j + 2) 1 (-(2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1))) 0 := by
  unfold extGate
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [show (6 * j + 2 + t - 2) / 6 + 1 = j + 1 by omega, show (6 * j + 2 + t - 2) % 6 = t by omega,
    show cb + 6 * (j + 1) - 5 = cb + 6 * j + 1 by omega, show cb + 6 * (j + 1) - 3 = cb + 6 * j + 3 by omega,
    show cb + 6 * (j + 1) - 2 = cb + 6 * j + 4 by omega, show cb + 6 * (j + 1 - 1) = cb + 6 * j by omega,
    show cb + 6 * (j + 1) - 1 = cb + 6 * j + 5 by omega, show cb + 6 * (j + 1) - 4 = cb + 6 * j + 2 by omega]

end shapes

theorem tv_ext (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (σ : ℕ) (hσ : σ < 4) (i : ℕ) (hi : i < 2) (cb : ℕ)
    (hcb : cb = 2 + σ * SL n m B + i * XL n) (r : ℕ) (hr : r < XL n) :
    tv (tlBuild n m Γ B) π y (cb + r) =
      clip ((extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).a *
          tv (tlBuild n m Γ B) π y (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).l +
        (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).b *
          tv (tlBuild n m Γ B) π y (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).r +
        (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).c + π (cb + r - 2)) := by
  have hX := XL_ge n hn
  have hSL : 2 * XL n < SL n m B := by unfold SL P0 D0 W0; omega
  have ho : i * XL n + r < SL n m B := by interval_cases i <;> omega
  have := tv_slot n m Γ B hB hn hBn π y σ hσ (i * XL n + r) ho
  have hs : slotGate n m Γ B σ (i * XL n + r) = extGate n i (if i = 0 then σ % 2 else σ / 2) cb r := by
    unfold slotGate
    have hd : (i * XL n + r) / XL n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    have hm : (i * XL n + r) % XL n = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [if_pos (by interval_cases i <;> omega)]
    simp only [hd, hm, hcb]
  rw [hs] at this
  rw [show cb + r - 2 = σ * SL n m B + (i * XL n + r) by omega,
    show cb + r = 2 + σ * SL n m B + (i * XL n + r) by omega, this]

theorem ext_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (i : Fin 2) :
    ExtHyp n i (((if (i : ℕ) = 0 then σ % 2 else σ / 2 : ℕ)) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v)
      (2 + σ * SL n m B + i * XL n) π := by
  have hX := XL_ge n hn
  have hXe : XL n = 6 * n - 4 := rfl
  set cb := 2 + σ * SL n m B + i * XL n with hcb
  have T := fun y r hr => tv_ext n m Γ B hB hn hBn π y σ hσ i i.2 cb hcb r hr
  have hc2 : 2 ≤ cb := by omega
  have hiv : ∀ y : Fin 2 → ℝ, tv (tlBuild n m Γ B) π y (i : ℕ) = y i := by
    intro y; fin_cases i
    · exact tv_zero _ _ _
    · exact tv_one _ _ _
  constructor
  · intro y; have := T y 0 (by omega); rw [Nat.add_zero] at this; rw [this, extGate_0]; simp [mkG]
  · intro y; have := T y 1 (by omega); rw [this, extGate_1]; simp only [mkG]
    rw [hiv]; congr 1; simp [NQ]; push_cast; ring_nf
    split_ifs <;> simp
  · intro y j hj
    have := T y (6 * j + 2 + 0) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, mkG] at this
    rw [show cb + 6 * j + 2 = cb + (6 * j + 2 + 0) by ring, this]; congr 1; simp [KQ]; push_cast
    rw [show cb + (6 * j + 2 + 0) - 2 = cb + 6 * j by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 1) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 3 = cb + (6 * j + 2 + 1) by ring, this]; congr 1; simp [KQ]; push_cast
    rw [show cb + (6 * j + 2 + 1) - 2 = cb + 6 * j + 1 by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 2) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 4 = cb + (6 * j + 2 + 2) by ring, this]; congr 1; simp [KQ]; push_cast
    rw [show cb + (6 * j + 2 + 2) - 2 = cb + 6 * j + 2 by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 3) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 5 = cb + (6 * j + 2 + 3) by ring, this]; congr 1; simp
    rw [show cb + (6 * j + 2 + 3) - 2 = cb + 6 * j + 3 by omega]
  · intro y j hj
    have := T y (6 * j + 2 + 4) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 6 = cb + (6 * j + 2 + 4) by ring, this]; congr 1; push_cast
    rw [show cb + (6 * j + 2 + 4) - 2 = cb + 6 * j + 4 by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 5) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 7 = cb + (6 * j + 2 + 5) by ring, this]; congr 1; push_cast
    rw [show cb + (6 * j + 2 + 5) - 2 = cb + 6 * j + 5 by omega]; try ring

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem bv_and (p q : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (2 * bv p + 2 * bv q + (-5 / 2) + π) = bv (p && q) := by
  have := abs_lt.mp hπ
  cases p <;> cases q <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_or (p q : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (2 * bv p + 2 * bv q + (-1 / 2) + π) = bv (p || q) := by
  have := abs_lt.mp hπ
  cases p <;> cases q <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_not (p : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (-2 * bv p + 0 * bv p + 3 / 2 + π) = bv (!p) := by
  have := abs_lt.mp hπ
  cases p <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_copy (p : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (2 * bv p + 0 * bv p + (-1 / 2) + π) = bv p := by
  have := abs_lt.mp hπ
  cases p <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_const (p : Bool) (y π : ℝ) (hπ : |π| < 1 / 2) :
    clip (0 * y + 0 * y + (if p then 2 else -1) + π) = bv p := by
  have := abs_lt.mp hπ
  cases p <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

def gv (ws : List Bool) : ConstrSOSP.Gate → Bool
  | .andG i j => ws.getD i false && ws.getD j false
  | .orG i j => ws.getD i false || ws.getD j false
  | .notG i => !(ws.getD i false)

def wiresTo (B : ConstrSOSP.Circuit) (inp : List Bool) (k : ℕ) : List Bool :=
  (B.gates.take k).foldl (fun ws g => ws ++ [gv ws g]) inp

theorem wiresTo_length (B : ConstrSOSP.Circuit) (inp : List Bool) (k : ℕ) (hk : k ≤ B.gates.length) :
    (wiresTo B inp k).length = inp.length + k := by
  induction k with
  | zero => simp [wiresTo]
  | succ k ih =>
    unfold wiresTo
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    unfold wiresTo at ih; rw [ih (by omega)]; ring

theorem wiresTo_succ (B : ConstrSOSP.Circuit) (inp : List Bool) (k : ℕ) (hk : k < B.gates.length) :
    wiresTo B inp (k + 1) = wiresTo B inp k ++ [gv (wiresTo B inp k) B.gates[k]] := by
  unfold wiresTo
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  simp

theorem eval_eq_wires (B : ConstrSOSP.Circuit) (inp : List Bool) :
    B.eval inp = B.outs.map (fun o => (wiresTo B inp B.gates.length).getD o false) := by
  unfold ConstrSOSP.Circuit.eval wiresTo
  rw [List.take_length]
  rfl

theorem bool_sim (B : ConstrSOSP.Circuit) (hB : B.WF) (inp : List Bool) (hinp : inp.length = B.n)
    (V : ℕ → ℝ) (wb : ℕ) (π : ℕ → ℝ) (hπ : ∀ k, |π k| < 1 / 2)
    (hin : ∀ w, w < B.n → V (wb + w) = bv (inp.getD w false))
    (hg : ∀ k (hk : k < B.gates.length), V (wb + B.n + k) =
      clip (((boolGate wb B.gates[k]).a : ℝ) * V (boolGate wb B.gates[k]).l +
        ((boolGate wb B.gates[k]).b : ℝ) * V (boolGate wb B.gates[k]).r + ((boolGate wb B.gates[k]).c : ℝ) +
        π (wb + B.n + k - 2))) :
    ∀ k, k ≤ B.gates.length → ∀ w, w < B.n + k → V (wb + w) = bv ((wiresTo B inp k).getD w false) := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    simp only [wiresTo, List.take_zero, List.foldl_nil]
    exact hin w (by omega)
  | succ k ih =>
    intro hk w hw
    have hlen := wiresTo_length B inp k (by omega)
    rw [wiresTo_succ B inp k (by omega)]
    rcases (by omega : w < B.n + k ∨ w = B.n + k) with h | h
    · rw [ih (by omega) w h]
      congr 1
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < (wiresTo B inp k).length)]
    · subst h
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, hinp, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hgk := hg k (by omega)
      have hv := hB.1 k (by omega)
      have hk' : k < B.gates.length := by omega
      revert hgk hv
      generalize B.gates[k] = g
      intro hgk hv
      cases g with
      | andG i j =>
        simp only at hv
        rw [show wb + (B.n + k) = wb + B.n + k by ring, hgk]; simp only [boolGate, mkG]
        rw [ih (by omega) i hv.1, ih (by omega) j hv.2]
        push_cast
        exact bv_and _ _ _ (hπ _)
      | orG i j =>
        simp only at hv
        rw [show wb + (B.n + k) = wb + B.n + k by ring, hgk]; simp only [boolGate, mkG]
        rw [ih (by omega) i hv.1, ih (by omega) j hv.2]
        push_cast
        exact bv_or _ _ _ (hπ _)
      | notG i =>
        simp only at hv
        rw [show wb + (B.n + k) = wb + B.n + k by ring, hgk]; simp only [boolGate, mkG]
        rw [ih (by omega) i hv]
        push_cast
        exact bv_not _ _ (hπ _)

theorem bool_out (B : ConstrSOSP.Circuit) (hB : B.WF) (inp : List Bool) (hinp : inp.length = B.n)
    (V : ℕ → ℝ) (wb : ℕ) (π : ℕ → ℝ) (hπ : ∀ k, |π k| < 1 / 2)
    (hin : ∀ w, w < B.n → V (wb + w) = bv (inp.getD w false))
    (hg : ∀ k (hk : k < B.gates.length), V (wb + B.n + k) =
      clip (((boolGate wb B.gates[k]).a : ℝ) * V (boolGate wb B.gates[k]).l +
        ((boolGate wb B.gates[k]).b : ℝ) * V (boolGate wb B.gates[k]).r + ((boolGate wb B.gates[k]).c : ℝ) +
        π (wb + B.n + k - 2))) (k : ℕ) (hk : k < B.outs.length) :
    V (wb + B.outs.getD k 0) = bv ((B.eval inp).getD k false) := by
  have := bool_sim B hB inp hinp V wb π hπ hin hg B.gates.length le_rfl
  rw [eval_eq_wires]
  rw [List.getD_eq_getElem _ _ hk]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  exact this _ (hB.2.2 _ (List.getElem_mem hk))

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem cfr_abs (e : ℕ) : |cfr e| = 1 / 2 ^ (e / 2 + 1) := by
  unfold cfr; split_ifs <;> simp [abs_div]

theorem Tsum_even (k : ℕ) : ∑ e' ∈ Finset.range (2 * k), (1 : ℝ) / 2 ^ (e' / 2 + 1) = 2 - 2 / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    field_simp; ring

theorem Tsum_le (e : ℕ) : ∑ e' ∈ Finset.range e, (1 : ℝ) / 2 ^ (e' / 2 + 1) ≤ 2 := by
  calc ∑ e' ∈ Finset.range e, (1 : ℝ) / 2 ^ (e' / 2 + 1)
      ≤ ∑ e' ∈ Finset.range (2 * e), (1 : ℝ) / 2 ^ (e' / 2 + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = 2 - 2 / 2 ^ e := Tsum_even e
    _ ≤ 2 := by have : (0:ℝ) ≤ 2 / 2 ^ e := by positivity
                linarith

theorem bv_nn (b : Bool) : 0 ≤ bv b := by cases b <;> simp [bv]
theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

theorem partial_bound (b : ℕ → Bool) (e : ℕ) :
    |∑ e' ∈ Finset.range e, cfr e' * bv (b e')| ≤ 2 := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun e' _ => ?_) (Tsum_le e))
  rw [abs_mul, cfr_abs, abs_of_nonneg (bv_nn _)]
  have := bv_le (b e')
  have : (0:ℝ) ≤ 1 / 2 ^ (e' / 2 + 1) := by positivity
  nlinarith

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem data_chain (n m : ℕ) (hn : 1 ≤ n) (V : ℕ → ℝ) (db rv : ℕ) (bitv : ℕ → ℕ) (π : ℕ → ℝ)
    (H : DataHyp n m V db rv bitv π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hδ : (m + 2) * δ ≤ 1 / 1000)
    (R E : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hE : |2 ^ (n - 1) * E| ≤ 1 / 1000)
    (hrv : V rv = 1 / 4 + R / 2 ^ (n + 1) + E) (b : ℕ → Bool) (hb : ∀ e, e < 2 * m → V (bitv e) = bv (b e)) :
    V db = 3 / 8 + R / 4 + (2 ^ (n - 1) * E + π (db - 2)) ∧
    ∀ e, e ≤ 2 * m → V (db + 1 + 3 * e) = 1 / 2 + (∑ e' ∈ Finset.range e, cfr e' * bv (b e')) *
      (V db - 1 / 2) + CS db b π e := by
  have hpb : ∀ k, -δ ≤ π k ∧ π k ≤ δ := fun k => abs_le.mp (hπ k)
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hπ 0)
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hδs : δ ≤ 1 / 1000 := by nlinarith
  have hE' := abs_le.mp hE
  have hU : V db = 3 / 8 + R / 4 + (2 ^ (n - 1) * E + π (db - 2)) := by
    rw [H.U, hrv]
    have e1 : (2:ℝ) ^ (n - 1) * (1 / 4 + R / 2 ^ (n + 1) + E) + 0 * (1 / 4 + R / 2 ^ (n + 1) + E) +
        (3 / 8 - 2 ^ n / 8) + π (db - 2) = 3 / 8 + R / 4 + (2 ^ (n - 1) * E + π (db - 2)) := by
      have h1 : (2:ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      have h2 : (2:ℝ) ^ (n + 1) = 4 * 2 ^ (n - 1) := by rw [pow_succ, h1]; ring
      rw [h1, h2]; field_simp; ring
    rw [e1]; apply clip_of <;> linarith [hpb (db - 2)]
  refine ⟨hU, ?_⟩
  have hUb : |V db - 1 / 2| ≤ 1 / 8 + 1 / 500 := by
    rw [hU, abs_le]; constructor <;> linarith [hpb (db - 2)]
  have hCS : ∀ e, |CS db b π e| ≤ (3 * e + 1) * δ := by
    intro e
    unfold CS
    induction e with
    | zero => simpa using hπ _
    | succ e ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      have hc := cfr_abs e
      have hcl : |cfr e| ≤ 1 := by rw [hc]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have h1 : |cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1))| ≤ 2 * δ := by
        rw [abs_mul]
        have : |bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)| ≤ 2 * δ := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_of_nonneg (bv_nn _)]
          nlinarith [bv_le (b e), bv_nn (b e), hπ (db + 3 * e), hπ (db + 3 * e + 1), abs_nonneg (π (db + 3 * e))]
        nlinarith [abs_nonneg (cfr e)]
      calc _ ≤ |π (db - 1) + ∑ x ∈ Finset.range e, (cfr x * (bv (b x) * π (db + 3 * x) + π (db + 3 * x + 1)) +
            π (db + 3 * x + 2))| + (|cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1))| +
            |π (db + 3 * e + 2)|) := by
            refine le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ (3 * e + 1) * δ + (2 * δ + δ) := add_le_add ih (add_le_add h1 (hπ _))
        _ = (3 * ((e + 1 : ℕ) : ℝ) + 1) * δ := by push_cast; ring
  intro e
  induction e with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, add_zero, Nat.mul_zero, CS]
    rw [H.S0]; apply clip_eq' (by ring) <;> linarith [hpb (db - 1)]
  | succ e ih =>
    intro he
    have ih' := ih (by omega)
    have hb' := hb e (by omega)
    have hBM : V (db + 2 + 3 * e) = bv (b e) * (V db + π (db + 3 * e)) := by
      rw [H.BM e (by omega), hb']
      cases b e <;> simp [bv]
      · apply clip_lo; linarith [hpb (db + 3 * e), abs_le.mp hUb]
      · apply clip_eq' (by ring) <;> linarith [hpb (db + 3 * e), abs_le.mp hUb]
    have hBM2 : V (db + 3 + 3 * e) = 1 / 2 + bv (b e) * (V db - 1 / 2) +
        (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)) := by
      rw [H.BM2 e (by omega), hBM, hb']
      cases b e <;> simp [bv] <;> (apply clip_eq' (by ring) <;> linarith [hpb (db + 3 * e), hpb (db + 3 * e + 1), abs_le.mp hUb])
    rw [show db + 1 + 3 * (e + 1) = db + 4 + 3 * e by ring, H.S e (by omega), hBM2, ih']
    have hsum := Finset.sum_range_succ (fun e' => cfr e' * bv (b e')) e
    have hcs : CS db b π (e + 1) = CS db b π e +
        (cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)) + π (db + 3 * e + 2)) := by
      unfold CS; rw [Finset.sum_range_succ]; ring
    rw [hsum, hcs]
    have hP := partial_bound b (e + 1)
    rw [Finset.sum_range_succ] at hP
    have hC := hCS (e + 1)
    have hCe : (3 * ((e + 1 : ℕ) : ℝ) + 1) * δ ≤ 1 / 100 := by
      have : ((e + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast he
      nlinarith
    rw [hcs] at hC
    have key : (∑ x ∈ Finset.range e, cfr x * bv (b x) + cfr e * bv (b e)) * (V db - 1 / 2) ∈ Set.Icc (-(1/4 + 1/250)) (1/4 + 1/250) := by
      have := abs_mul (∑ x ∈ Finset.range e, cfr x * bv (b x) + cfr e * bv (b e)) (V db - 1 / 2)
      have h2 : |(∑ x ∈ Finset.range e, cfr x * bv (b x) + cfr e * bv (b e)) * (V db - 1 / 2)| ≤ 2 * (1/8 + 1/500) := by
        rw [this]; exact mul_le_mul hP hUb (abs_nonneg _) (by norm_num)
      constructor <;> linarith [abs_le.mp h2]
    rw [clip_of]
    · ring
    · linarith [key.1, key.2, abs_le.mp hC, hpb (db + 3 * e + 2)]
    · linarith [key.1, key.2, abs_le.mp hC, hpb (db + 3 * e + 2)]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem tv_mk (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (σ : ℕ) (hσ : σ < 4) (o : ℕ) (ho : o < SL n m B)
    (l r : ℕ) (a b c : ℚ) (hs : slotGate n m Γ B σ o = mkG l r a b c) (v : ℕ)
    (hv : v = 2 + σ * SL n m B + o) (p : ℕ) (hp : p = σ * SL n m B + o) :
    tv (tlBuild n m Γ B) π y v = clip ((a : ℝ) * tv (tlBuild n m Γ B) π y l +
      (b : ℝ) * tv (tlBuild n m Γ B) π y r + (c : ℝ) + π p) := by
  subst hv hp
  rw [tv_slot n m Γ B hB hn hBn π y σ hσ o ho, hs]
  simp only [mkG]

theorem bd_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) :
    tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + 2 * XL n) =
      clip (1 * tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + XL n - 2) +
        1 * tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + 2 * XL n - 2) + (-1 / 8) +
        π (σ * SL n m B + 2 * XL n)) := by
  have hX := XL_ge n hn
  have hs : slotGate n m Γ B σ (2 * XL n) =
      mkG (2 + σ * SL n m B + XL n - 2) (2 + σ * SL n m B + 2 * XL n - 2) 1 1 (-1 / 8) := by
    unfold slotGate; rw [if_neg (by omega), if_pos rfl]
  rw [tv_mk n m Γ B hB hn hBn π y σ hσ (2 * XL n) (by unfold SL P0 D0 W0; omega) _ _ _ _ _ hs _ rfl _ rfl]
  congr 1; push_cast; ring

theorem wire_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) (w : ℕ) (hw : w < B.n) :
    tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + W0 n + w) =
      clip ((wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).a *
          tv (tlBuild n m Γ B) π y (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).l +
        (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).b *
          tv (tlBuild n m Γ B) π y (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).r +
        (wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w).c + π (σ * SL n m B + W0 n + w)) := by
  have hX := XL_ge n hn
  have hW : W0 n = 2 * XL n + 1 := rfl
  have hs : slotGate n m Γ B σ (W0 n + w) = wireGate n (σ % 2) (σ / 2) (2 + σ * SL n m B) w := by
    unfold slotGate; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [Nat.add_sub_cancel_left]
  have ho : W0 n + w < SL n m B := by unfold SL P0 D0; omega
  rw [show 2 + σ * SL n m B + W0 n + w = 2 + σ * SL n m B + (W0 n + w) by ring,
    show σ * SL n m B + W0 n + w = σ * SL n m B + (W0 n + w) by ring,
    tv_slot n m Γ B hB hn hBn π y σ hσ _ ho, hs]

theorem bool_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) :
    ∀ k (hk : k < B.gates.length),
      tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + W0 n + B.n + k) =
      clip (((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).a : ℝ) *
          tv (tlBuild n m Γ B) π y (boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).l +
        ((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).b : ℝ) *
          tv (tlBuild n m Γ B) π y (boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).r +
        ((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).c : ℝ) +
        π (2 + σ * SL n m B + W0 n + B.n + k - 2)) := by
  intro k hk
  have hX := XL_ge n hn
  have hW : W0 n = 2 * XL n + 1 := rfl
  have hD : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hs : slotGate n m Γ B σ (W0 n + B.n + k) = boolGate (2 + σ * SL n m B + W0 n) B.gates[k] := by
    unfold slotGate
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show W0 n + B.n + k - W0 n - B.n = k by omega, List.getD_eq_getElem _ _ hk]
  have ho : W0 n + B.n + k < SL n m B := by unfold SL P0; omega
  rw [show 2 + σ * SL n m B + W0 n + B.n + k = 2 + σ * SL n m B + (W0 n + B.n + k) by ring,
    show 2 + σ * SL n m B + (W0 n + B.n + k) - 2 = σ * SL n m B + (W0 n + B.n + k) by omega,
    tv_slot n m Γ B hB hn hBn π y σ hσ _ ho, hs]

theorem slot_data (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hn : 1 ≤ n) (σ i r : ℕ) (hi : i < 2)
    (hr : r < 6 * m + 2) :
    slotGate n m Γ B σ (D0 n B + i * (6 * m + 2) + r) =
      dataGate n m i (2 + σ * SL n m B + W0 n) (2 + σ * SL n m B + i * XL n + XL n - 1)
        (2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) B r := by
  have hX := XL_ge n hn
  have hW : W0 n = 2 * XL n + 1 := rfl
  have hD : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hP : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hq : (D0 n B + i * (6 * m + 2) + r - D0 n B) / (6 * m + 2) = i := by
    rw [show D0 n B + i * (6 * m + 2) + r - D0 n B = r + i * (6 * m + 2) by omega,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hm : (D0 n B + i * (6 * m + 2) + r - D0 n B) % (6 * m + 2) = r := by
    rw [show D0 n B + i * (6 * m + 2) + r - D0 n B = r + i * (6 * m + 2) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hlt : i * (6 * m + 2) + r < 2 * (6 * m + 2) := by interval_cases i <;> omega
  unfold slotGate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [hq, hm]

theorem dataGate_t (n m i wb rv db : ℕ) (B : ConstrSOSP.Circuit) (e t : ℕ) (ht : t < 3) :
    dataGate n m i wb rv db B (2 + 3 * e + t) =
      if t = 0 then mkG db (wb + B.outs.getD ((1 + 2 * i + e % 2) * m + e / 2) 0) 1 1 (-1)
      else if t = 1 then mkG (db + 2 + 3 * e) (wb + B.outs.getD ((1 + 2 * i + e % 2) * m + e / 2) 0) 1
        (-1 / 2) (1 / 2)
      else mkG (db + 3 * e + 1) (db + 3 * e + 3) 1
        ((if e % 2 = 0 then 1 else -1) / 2 ^ (e / 2 + 1))
        (-((if e % 2 = 0 then 1 else -1) / 2 ^ (e / 2 + 1)) / 2) := by
  unfold dataGate
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [show (2 + 3 * e + t - 2) / 3 = e by omega, show (2 + 3 * e + t - 2) % 3 = t by omega]

theorem data_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) (i : ℕ) (hi : i < 2) :
    DataHyp n m (tv (tlBuild n m Γ B) π y) (2 + σ * SL n m B + D0 n B + i * (6 * m + 2))
      (2 + σ * SL n m B + i * XL n + XL n - 1)
      (fun e => 2 + σ * SL n m B + W0 n + B.outs.getD ((1 + 2 * i + e % 2) * m + e / 2) 0) π := by
  have hX := XL_ge n hn
  have hP : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hSL : SL n m B = P0 n m B + m + 20 := rfl
  have hlt : ∀ r, r < 6 * m + 2 → D0 n B + i * (6 * m + 2) + r < SL n m B := by
    intro r hr; have : i * (6 * m + 2) + r < 2 * (6 * m + 2) := by interval_cases i <;> omega
    omega
  have T := fun r (hr : r < 6 * m + 2) l rr a b c
      (hg : dataGate n m i (2 + σ * SL n m B + W0 n) (2 + σ * SL n m B + i * XL n + XL n - 1)
        (2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) B r = mkG l rr a b c) =>
    tv_mk n m Γ B hB hn hBn π y σ hσ _ (hlt r hr) l rr a b c
      ((slot_data n m Γ B hn σ i r hi hr).trans hg)
  constructor
  · rw [T 0 (by omega) _ _ _ _ _ (by unfold dataGate; rw [if_pos rfl]) (2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) (by omega) ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) - 2) (by omega)]
    congr 1; push_cast; ring
  · rw [T 1 (by omega) _ _ _ _ _ (by unfold dataGate; rw [if_neg (by norm_num), if_pos rfl]) ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 1) (by omega)
      ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) - 1) (by omega)]
    congr 1; push_cast; ring
  · intro e he
    rw [T (2 + 3 * e + 0) (by omega) _ _ _ _ _ (by rw [dataGate_t _ _ _ _ _ _ _ _ _ (by norm_num)]; rfl)
      ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 2 + 3 * e) (by omega) ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 3 * e) (by omega)]
    congr 1; push_cast; ring
  · intro e he
    rw [T (2 + 3 * e + 1) (by omega) _ _ _ _ _ (by rw [dataGate_t _ _ _ _ _ _ _ _ _ (by norm_num)]; rfl)
      ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 3 + 3 * e) (by omega) ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 3 * e + 1) (by omega)]
    congr 1; push_cast; ring
  · intro e he
    rw [T (2 + 3 * e + 2) (by omega) _ _ _ _ _ (by rw [dataGate_t _ _ _ _ _ _ _ _ _ (by norm_num)]; rfl)
      ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 4 + 3 * e) (by omega) ((2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 3 * e + 2) (by omega)]
    rw [show (2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 3 * e + 1 = (2 + σ * SL n m B + D0 n B + i * (6 * m + 2)) + 1 + 3 * e by ring]
    congr 1; unfold cfr; split_ifs <;> push_cast <;> ring

theorem slot_piece (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hn : 1 ≤ n) (σ p : ℕ)
    (hp : P0 n m B + p < SL n m B) :
    slotGate n m Γ B σ (P0 n m B + p) = pieceGate n m Γ B (2 + σ * SL n m B) p := by
  have hX := XL_ge n hn
  have hW : W0 n = 2 * XL n + 1 := rfl
  have hD : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hP : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  unfold slotGate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [Nat.add_sub_cancel_left]

set_option maxHeartbeats 1000000 in
theorem piece_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) :
    PieceHyp n m (Γ : ℝ) (tv (tlBuild n m Γ B) π y) (2 + σ * SL n m B + P0 n m B)
      (2 + σ * SL n m B + D0 n B + 6 * m + 1) (2 + σ * SL n m B + D0 n B + (6 * m + 2) + 6 * m + 1)
      (2 + σ * SL n m B + XL n - 1) (2 + σ * SL n m B + 2 * XL n - 1) (2 + σ * SL n m B + 2 * XL n)
      (fun k => 2 + σ * SL n m B + W0 n + B.outs.getD k 0) π := by
  have hX := XL_ge n hn
  have hW : W0 n = 2 * XL n + 1 := rfl
  have hD : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hP : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hSL : SL n m B = P0 n m B + m + 20 := rfl
  have T := fun p (hp : P0 n m B + p < SL n m B) l rr a b c
      (hg : pieceGate n m Γ B (2 + σ * SL n m B) p = mkG l rr a b c) =>
    tv_mk n m Γ B hB hn hBn π y σ hσ _ hp l rr a b c ((slot_piece n m Γ B hn σ p hp).trans hg)
  constructor
  ·
    rw [T (0) (by omega) (2 + σ * SL n m B + D0 n B + 6 * m + 1) (2 + σ * SL n m B + D0 n B + (6 * m + 2) + 6 * m + 1) (4 / NQ n) (4 / NQ n) (1 / 4 - 4 / NQ n)
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B)) (by omega) ((2 + σ * SL n m B + P0 n m B) - 2) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    intro k hk
    rw [T (1 + k) (by omega) ((2 + σ * SL n m B + P0 n m B) + k) (2 + σ * SL n m B + W0 n + B.outs.getD k 0) 1 (1 / 2 ^ (1 + k + 1)) 0
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + 1 + k) (by omega) ((2 + σ * SL n m B + P0 n m B) + k - 1) (by omega)]
    congr 1; push_cast; ring
  ·
    rw [T (m + 1) (by omega) ((2 + σ * SL n m B + P0 n m B) + m) ((2 + σ * SL n m B + P0 n m B) + m) 2 0 (-1 / 2)
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 1) (by omega) ((2 + σ * SL n m B + P0 n m B) + m - 1) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    rw [T (m + 2) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 1) (2 + σ * SL n m B + XL n - 1) 1 (-(Γ * 2 ^ (n + 2) / NQ n)) (Γ * (2 ^ n + 1) / NQ n + Γ / (2 * NQ n))
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 2) (by omega) ((2 + σ * SL n m B + P0 n m B) + m) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    rw [T (m + 3) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 1) (2 + σ * SL n m B + 2 * XL n - 1) 1 (-(Γ * 2 ^ (n + 2) / NQ n)) (Γ * (2 ^ n + 1) / NQ n + Γ / (2 * NQ n))
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 3) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 1) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    rw [T (m + 4) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 1) (2 + σ * SL n m B + XL n - 1) 1 (Γ * 2 ^ (n + 2) / NQ n) (-(Γ * (2 ^ n + 1) / NQ n) + Γ / (2 * NQ n))
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 4) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 2) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    rw [T (m + 5) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 1) (2 + σ * SL n m B + 2 * XL n - 1) 1 (Γ * 2 ^ (n + 2) / NQ n) (-(Γ * (2 ^ n + 1) / NQ n) + Γ / (2 * NQ n))
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 5) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 3) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    rw [T (m + 6) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 1) ((2 + σ * SL n m B + P0 n m B) + m + 1) (3 / 4) 0 (1 / 8)
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 6) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 4) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    intro j hj
    rw [T (m + 7 + j) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 2 + j) ((2 + σ * SL n m B + P0 n m B) + m + 2 + j) (3 / 4) 0 (1 / 8)
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 7 + j) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 5 + j) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    intro j hj
    rw [T (m + 11 + 2 * j) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 9 - j) ((2 + σ * SL n m B + P0 n m B) + m + 10 + 2 * j) 1 (-1) 0
      (by interval_cases j <;> (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 11 + 2 * j) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 9 + 2 * j) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    intro j hj
    rw [T (m + 12 + 2 * j) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 9 - j) ((2 + σ * SL n m B + P0 n m B) + m + 11 + 2 * j) 1 (-1) 0
      (by interval_cases j <;> (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 12 + 2 * j) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 10 + 2 * j) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring
  ·
    rw [T (m + 19) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 18) (2 + σ * SL n m B + 2 * XL n) (4 / 3) (-2) (-1 / 6)
      (by (simp only [pieceGate, ↓reduceIte]; repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]); try (congr 1 <;> first | rfl | omega | simp only [Nat.add_sub_cancel_left])))
      ((2 + σ * SL n m B + P0 n m B) + m + 19) (by omega) ((2 + σ * SL n m B + P0 n m B) + m + 17) (by omega)]
    congr 1; (try simp only [NQ]); push_cast; ring

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25 NetworkEquilibriumCLS.LinearNash.FGHS25.TLB NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem solution (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) :
    ∀ k (hk : k < B.gates.length),
      tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + W0 n + B.n + k) =
      clip (((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).a : ℝ) *
          tv (tlBuild n m Γ B) π y (boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).l +
        ((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).b : ℝ) *
          tv (tlBuild n m Γ B) π y (boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).r +
        ((boolGate (2 + σ * SL n m B + W0 n) B.gates[k]).c : ℝ) +
        π (2 + σ * SL n m B + W0 n + B.n + k - 2)) :=
  NetworkEquilibriumCLS.LinearNash.FGHS25.LC.bool_hyp n m Γ B hB hn hBn π σ hσ y
