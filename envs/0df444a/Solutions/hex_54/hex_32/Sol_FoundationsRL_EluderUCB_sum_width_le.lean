-- Prove2me | solution 1 for FoundationsRL.EluderUCB.sum_width_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:19:07.907647+00:00
-- url     : https://prove2.me/submissions/03346770-7be8-4ba0-864f-abf5239fe707

import Mathlib
import Definitions.hex_6a.hex_1c.Def_FoundationsRL_EluderUCB_edim
import Definitions.hex_29.hex_dd.Def_FoundationsRL_EluderUCB_width
import Theorems.hex_e8.hex_13.Thm_FoundationsRL_EluderUCB_sorted_width_le
import Theorems.hex_35.hex_94.Thm_FoundationsRL_EluderUCB_sum_width_split

open scoped ENNReal
open FoundationsRL.EluderUCB

universe u

theorem width_mem_SWs {Act : Type*} (F : Set (Act → ℝ))
    (hF : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) (fstar : Act → ℝ) (hfstar : fstar ∈ F)
    (β : ℝ) (hβ : 0 ≤ β) (π : ℕ → Act) (t : ℕ) (p : Act) :
    width F fstar β π t p = (((width F fstar β π t p).toReal : ℝ) : EReal) ∧
      0 ≤ (width F fstar β π t p).toReal ∧ (width F fstar β π t p).toReal ≤ 1 := by
  have h1 : width F fstar β π t p ≤ 1 := by
    unfold width
    refine iSup₂_le fun f hf => ?_
    have h1 := (hF f hf.1 p).2
    have h2 := (hF fstar hfstar p).1
    exact_mod_cast (show f p - fstar p ≤ 1 by linarith)
  have h0 : (0 : EReal) ≤ width F fstar β π t p := by
    unfold width
    refine le_iSup₂_of_le fstar ⟨hfstar, by simp [hβ]⟩ ?_
    simp
  have htop : width F fstar β π t p ≠ ⊤ :=
    ne_top_of_le_ne_top (by exact_mod_cast EReal.coe_ne_top 1) h1
  have hbot : width F fstar β π t p ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) h0
  have hc := EReal.coe_toReal htop hbot
  refine ⟨hc.symm, ?_, ?_⟩
  · have : ((0 : ℝ) : EReal) ≤ ((width F fstar β π t p).toReal : EReal) := by
      rw [hc]; exact_mod_cast h0
    exact_mod_cast this
  · have : ((width F fstar β π t p).toReal : EReal) ≤ ((1 : ℝ) : EReal) := by
      rw [hc]; exact_mod_cast h1
    exact_mod_cast this

theorem sum_inv_sqrt_le_SWs (T : ℕ) :
    ∑ τ ∈ Finset.Icc 1 T, 1 / Real.sqrt τ ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hx := Real.sqrt_nonneg (n : ℝ)
    have hy : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hx2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
    have hy2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have key : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ hy]
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n)]
    linarith

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ {Act : Type u} (F : Set (Act → ℝ))
    (_ : ∀ f ∈ F, ∀ p, f p ∈ Set.Icc (0 : ℝ) 1) (fstar : Act → ℝ) (_ : fstar ∈ F)
    (β : ℝ) (_ : 1 ≤ β) (T : ℕ) (π : ℕ → Act) (ε : ℝ) (_ : 0 < ε),
    ENNReal.ofReal (∑ t ∈ Finset.Icc 1 T, (width F fstar (4 * β) π t (π t)).toReal) ≤
      ENNReal.ofReal C * ((ENNReal.ofReal β * (edim F ε : ℝ≥0∞) * (T : ℝ≥0∞)) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (ε * T)) := by
  refine ⟨5, by norm_num, ?_⟩
  intro Act F hF fstar hfstar β hβ T π ε hε
  set wr : ℕ → ℝ := fun t => (width F fstar (4 * β) π t (π t)).toReal with hwr
  have hwm := fun t => width_mem_SWs F hF fstar hfstar (4 * β) (by linarith) π t (π t)
  -- T = 0
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · subst hT0; simp
  rcases eq_or_ne (edim F ε) ⊤ with hE | hE
  · have h5 : ENNReal.ofReal β ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero]; linarith
    have hT' : (T : ℝ≥0∞) ≠ 0 := by exact_mod_cast hTpos.ne'
    rw [hE]
    simp only [ENat.toENNReal_top]
    rw [ENNReal.mul_top h5, ENNReal.top_mul hT', ENNReal.top_rpow_of_pos (by norm_num),
      top_add, ENNReal.mul_top (by norm_num)]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hE
  -- sorting
  set g : Fin T → ℝ := fun k => -wr ((k : ℕ) + 1) with hg
  set σ := Tuple.sort g with hσ
  have hσm : Monotone (g ∘ σ) := Tuple.monotone_sort g
  set i : ℕ → ℕ := fun τ => if h : 1 ≤ τ ∧ τ ≤ T then ((σ ⟨τ - 1, by omega⟩ : Fin T) : ℕ) + 1
    else τ with hidef
  have hival : ∀ τ (h : τ ∈ Finset.Icc 1 T),
      i τ = ((σ ⟨τ - 1, by have := Finset.mem_Icc.1 h; omega⟩ : Fin T) : ℕ) + 1 := by
    intro τ h
    have h' := Finset.mem_Icc.1 h
    simp only [hidef, dif_pos h']
  have hmaps : ∀ τ ∈ Finset.Icc 1 T, i τ ∈ Finset.Icc 1 T := by
    intro τ h
    rw [hival τ h, Finset.mem_Icc]
    have := (σ ⟨τ - 1, by have := Finset.mem_Icc.1 h; omega⟩).isLt
    omega
  have hinj : Set.InjOn i (Finset.Icc 1 T : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.1 ha
    have hb' := Finset.mem_Icc.1 hb
    rw [hival a ha, hival b hb] at hab
    have h2 := σ.injective (Fin.ext (by omega) :
      σ ⟨a - 1, by omega⟩ = σ ⟨b - 1, by omega⟩)
    have := congrArg Fin.val h2
    simp at this
    omega
  have hsurj : Set.SurjOn i (Finset.Icc 1 T : Set ℕ) (Finset.Icc 1 T : Set ℕ) := by
    intro t ht
    have ht' := Finset.mem_Icc.1 ht
    set k := σ.symm ⟨t - 1, by omega⟩ with hk
    refine ⟨(k : ℕ) + 1, ?_, ?_⟩
    · have := k.isLt
      simp only [Finset.coe_Icc, Set.mem_Icc]; omega
    · have hm : (k : ℕ) + 1 ∈ Finset.Icc 1 T := by
        have := k.isLt; rw [Finset.mem_Icc]; omega
      rw [hival _ hm]
      have : (⟨(k : ℕ) + 1 - 1, by have := k.isLt; omega⟩ : Fin T) = k := Fin.ext (by simp)
      rw [this, hk, Equiv.apply_symm_apply]
      simp only
      omega
  have hbij : Set.BijOn i (Finset.Icc 1 T) (Finset.Icc 1 T) := ⟨fun τ h => hmaps τ h, hinj, hsurj⟩
  have hmono : ∀ τ ∈ Finset.Icc 1 T, ∀ τ' ∈ Finset.Icc 1 T, τ ≤ τ' →
      width F fstar (4 * β) π (i τ') (π (i τ')) ≤ width F fstar (4 * β) π (i τ) (π (i τ)) := by
    intro τ h τ' h' hle
    have h1 := Finset.mem_Icc.1 h
    have h1' := Finset.mem_Icc.1 h'
    have := hσm (show (⟨τ - 1, by omega⟩ : Fin T) ≤ ⟨τ' - 1, by omega⟩ from
      Fin.mk_le_mk.2 (by omega))
    simp only [Function.comp, hg] at this
    rw [(hwm (i τ')).1, (hwm (i τ)).1, hival τ h, hival τ' h']
    exact_mod_cast (show wr (((σ ⟨τ' - 1, by omega⟩ : Fin T) : ℕ) + 1) ≤
      wr (((σ ⟨τ - 1, by omega⟩ : Fin T) : ℕ) + 1) by linarith)
  -- per-index bound
  have hper : ∀ τ ∈ Finset.Icc 1 T,
      wr (i τ) * (if ε < wr (i τ) then 1 else 0) ≤ Real.sqrt (5 * β * n) * (1 / Real.sqrt τ) := by
    intro τ h
    have hτpos : (0 : ℝ) < τ := by have := (Finset.mem_Icc.1 h).1; exact_mod_cast this
    split_ifs with hlt
    · have hw : (ε : EReal) < width F fstar (4 * β) π (i τ) (π (i τ)) := by
        rw [(hwm (i τ)).1]; exact_mod_cast hlt
      have hb := sorted_width_le F hF fstar hfstar β hβ T π i hbij hmono τ h ε hε hw
      rw [← hn] at hb
      simp only [ENat.toENNReal_coe] at hb
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast τ,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_div_of_pos hτpos,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
        ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at hb
      rw [mul_one, Real.sqrt_div' _ hτpos.le] at *
      calc wr (i τ) ≤ Real.sqrt (5 * β * n) / Real.sqrt τ := hb
        _ = Real.sqrt (5 * β * n) * (1 / Real.sqrt τ) := by ring
    · rw [mul_zero]; positivity
  have hsorted : ∑ t ∈ Finset.Icc 1 T, wr t * (if ε < wr t then 1 else 0) =
      ∑ τ ∈ Finset.Icc 1 T, wr (i τ) * (if ε < wr (i τ) then 1 else 0) :=
    (Finset.sum_nbij i hmaps hinj hsurj (fun _ _ => rfl)).symm
  have hmain : ∑ t ∈ Finset.Icc 1 T, wr t * (if ε < wr t then 1 else 0) ≤
      2 * Real.sqrt 5 * Real.sqrt (β * n * T) := by
    rw [hsorted]
    calc _ ≤ ∑ τ ∈ Finset.Icc 1 T, Real.sqrt (5 * β * n) * (1 / Real.sqrt τ) :=
          Finset.sum_le_sum hper
      _ = Real.sqrt (5 * β * n) * ∑ τ ∈ Finset.Icc 1 T, 1 / Real.sqrt τ := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (5 * β * n) * (2 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_SWs T) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt 5 * Real.sqrt (β * n * T) := by
          rw [show (5 : ℝ) * β * n = 5 * (β * n) by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_mul (show (0 : ℝ) ≤ β * n by positivity) (T : ℝ)]
          ring
  have hsplit := sum_width_split F hF fstar hfstar β (by linarith) T π ε hε
  have hs5 : Real.sqrt 5 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hreal : ∑ t ∈ Finset.Icc 1 T, wr t ≤ 5 * (Real.sqrt (β * n * T) + ε * T) := by
    have hq := Real.sqrt_nonneg (β * n * T)
    have hεT : 0 ≤ ε * T := by positivity
    have : 2 * Real.sqrt 5 * Real.sqrt (β * n * T) ≤ 5 * Real.sqrt (β * n * T) := by
      nlinarith
    linarith
  rw [← hn]
  simp only [ENat.toENNReal_coe]
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hreal
