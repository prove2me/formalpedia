-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_NDF_of_c7d982576565
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:12.139029+00:00
-- url     : https://prove2.me/submissions/59fb8a56-c69a-4cf5-9c58-4451f7509f04

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Theorems.hex_d8.hex_cd.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_q_bound_e46d3c607b46
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_stHH_mono_462ff76efdce
import Theorems.hex_7b.hex_c5.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_stVol_mono_e022f513c4e9
import Theorems.hex_16.hex_5b.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_dim_pos_ebf7229493d0
import Theorems.hex_cd.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_ev_L
import Theorems.hex_ad.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_ev_kLow
import Theorems.hex_50.hex_56.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RowsND_record_f192842959b4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : rows_AmpF Fm C1) (hT : rows_TiesF Fm C1 X Y) :
    rows_NDF Fm C1 X Y := by
  unfold rows_NDF
  intro Cg cb Cu cT CT C0 A
  obtain ⟨-, -, -, -, -, -, -, h10a, -, -, -, h14, -, -, -, -, hrest⟩ := hAdm
  obtain ⟨-, -, -, -, -, -, -, -, h6, -, h8, -, h10b, -, -, h20, -, -, h27, hVol⟩ := hrest Cg cb Cu cT CT C0 A
  obtain ⟨C27, h27⟩ := h27
  obtain ⟨CV, hVol⟩ := hVol
  obtain ⟨C20, h20⟩ := h20 3
  obtain ⟨c, hc27, hcV, hc20, hc2, hc27', hcV'⟩ : ∃ c : ℝ, C27 ≤ c ∧ CV ≤ c ∧ C20 ≤ c ∧ 2 ≤ c ∧
      2 - C27 ≤ c ∧ 2 - CV ≤ c := by
    refine ⟨|C27| + |CV| + |C20| + 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg C27, abs_nonneg CV, abs_nonneg C20, le_abs_self C27, le_abs_self CV,
        le_abs_self C20, neg_abs_le C27, neg_abs_le CV]
  obtain ⟨Ca, C2, Ch, hCh, hAm⟩ := hAmp Cg cb Cu cT CT C0 A (9 * c + 3)
  refine ⟨max c (max 1 (4 + (c ^ 2 + 2 * max (Ch - c) 0) * (6 * c + 2))), fun C hC => ?_⟩
  have hcC : c ≤ C := le_trans (le_max_left _ _) hC
  have hC1 : 1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hCV : 4 + (c ^ 2 + 2 * max (Ch - c) 0) * (6 * c + 2) ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have hCsq : 4 + (c ^ 2 + 2 * max (Ch - c) 0) * (6 * c + 2) ≤ C ^ 2 := by nlinarith
  obtain ⟨x1a, h20x⟩ := h20 c hc20
  obtain ⟨x2, h27x⟩ := h27
  obtain ⟨x3, hVx⟩ := hVol
  obtain ⟨x4, hAmx⟩ := hAm 1 one_pos
  obtain ⟨x5, h6x⟩ := h6 1 one_pos
  obtain ⟨x6, h8x⟩ := h8
  obtain ⟨x7, h10bx⟩ := h10b
  obtain ⟨x8, -, hkx⟩ := ev_kLow (Fm := Fm) (max C2 0)
  obtain ⟨x9, -, hLx⟩ := ev_L (Fm := Fm) 1
  unfold OwnEv
  refine ⟨|x1a| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9|, fun x hx0 i hx u u' hH => ?_⟩
  have ax := fun (a : ℝ) => le_abs_self a
  have bx := fun (a : ℝ) => abs_nonneg a
  have e1 : x1a ≤ x := by linarith [ax x1a, bx x2, bx x3, bx x4, bx x5, bx x6, bx x7, bx x8, bx x9]
  have e2 : x2 ≤ x := by linarith [ax x2, bx x1a, bx x3, bx x4, bx x5, bx x6, bx x7, bx x8, bx x9]
  have e3 : x3 ≤ x := by linarith [ax x3, bx x2, bx x1a, bx x4, bx x5, bx x6, bx x7, bx x8, bx x9]
  have e4 : x4 ≤ x := by linarith [ax x4, bx x2, bx x3, bx x1a, bx x5, bx x6, bx x7, bx x8, bx x9]
  have e5 : x5 ≤ x := by linarith [ax x5, bx x2, bx x3, bx x4, bx x1a, bx x6, bx x7, bx x8, bx x9]
  have e6 : x6 ≤ x := by linarith [ax x6, bx x2, bx x3, bx x4, bx x5, bx x1a, bx x7, bx x8, bx x9]
  have e7 : x7 ≤ x := by linarith [ax x7, bx x2, bx x3, bx x4, bx x5, bx x6, bx x1a, bx x8, bx x9]
  have e8 : x8 ≤ x := by linarith [ax x8, bx x2, bx x3, bx x4, bx x5, bx x6, bx x7, bx x1a, bx x9]
  have e9 : x9 ≤ x := by linarith [ax x9, bx x2, bx x3, bx x4, bx x5, bx x6, bx x7, bx x8, bx x1a]
  have hH' := hH
  obtain ⟨hH0, hSt, -⟩ := hH'
  have hH0' := hH0
  obtain ⟨hS0, -, -⟩ := hH0'
  obtain ⟨-, -, hm4, -, hlogf, -⟩ := hS0
  have hr1 : (1 : ℝ) ≤ ((Fm.D x i).R.rS : ℝ) := by exact_mod_cast hSt.1
  have hmr : ((Fm.D x i).R.m : ℝ) = 2 * ((Fm.D x i).R.rS : ℝ) + 2 := by
    have h : (Fm.D x i).R.m = 2 * (Fm.D x i).R.rS + 2 := by
      have h2 := (Fm.D x i).R.two_le_m
      obtain ⟨j, hj⟩ := (Fm.D x i).R.m_even
      unfold Formalism.BasicNotions.Ranks.rS
      omega
    exact_mod_cast h
  have hk3 : ((Fm.D x i).R.m : ℝ) + 3 ≤ (Fm.D x i).R.k := by exact_mod_cast (Fm.D x i).R.m_add_three_le_k
  have hf1 : (1 : ℝ) ≤ (Fm.D x i).R.f := by
    have h2 := (Fm.D x i).R.two_le_m
    have h : 1 ≤ (Fm.D x i).R.f := le_trans (Nat.one_le_pow _ _ (by omega)) hm4
    exact_mod_cast h
  have hL1 : (1 : ℝ) ≤ (Fm.L x i).sc.L := hLx x e9 i
  have hm1 : (1 : ℝ) ≤ (Fm.D x i).R.m := by linarith
  have ha2 : C2 * ((Fm.D x i).R.m : ℝ) ^ 2 ≤ (Fm.D x i).R.k := by
    have hM : 0 ≤ max C2 0 := le_max_right _ _
    have h1 : ((Fm.D x i).R.m : ℝ) ^ 2 ≤ ((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.D x i).R.f * (Fm.L x i).sc.L := by
      have hp : ((Fm.D x i).R.m : ℝ) ^ 2 ≤ ((Fm.D x i).R.m : ℝ) ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
      have hfl : (1 : ℝ) ≤ (Fm.D x i).R.f * (Fm.L x i).sc.L := one_le_mul_of_one_le_of_one_le hf1 hL1
      have h5 : (0 : ℝ) ≤ ((Fm.D x i).R.m : ℝ) ^ 5 := by positivity
      calc ((Fm.D x i).R.m : ℝ) ^ 2 ≤ ((Fm.D x i).R.m : ℝ) ^ 5 := hp
        _ = ((Fm.D x i).R.m : ℝ) ^ 5 * 1 := by ring
        _ ≤ ((Fm.D x i).R.m : ℝ) ^ 5 * ((Fm.D x i).R.f * (Fm.L x i).sc.L) := mul_le_mul_of_nonneg_left hfl h5
        _ = ((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.D x i).R.f * (Fm.L x i).sc.L := by ring
    have h2 : C2 * ((Fm.D x i).R.m : ℝ) ^ 2 ≤
        max C2 0 * (((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.D x i).R.f * (Fm.L x i).sc.L) :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (mul_le_mul_of_nonneg_left h1 hM)
    have h3 := hkx x e8 i
    calc C2 * ((Fm.D x i).R.m : ℝ) ^ 2 ≤
        max C2 0 * (((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.D x i).R.f * (Fm.L x i).sc.L) := h2
      _ = max C2 0 * ((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.D x i).R.f * (Fm.L x i).sc.L := by ring
      _ ≤ (Fm.D x i).R.k := h3
  have hcf : cF (Fm.D x i).R.f ≤ ((Fm.D x i).R.m : ℝ) := by
    have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hs : Real.sqrt ((Fm.D x i).R.rS : ℝ) ≤ ((Fm.D x i).R.rS : ℝ) := by
      have h1 : 1 ≤ Real.sqrt ((Fm.D x i).R.rS : ℝ) := Real.one_le_sqrt.mpr hr1
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ ((Fm.D x i).R.rS : ℝ) by linarith)
      nlinarith
    have hlf : Real.log ((Fm.D x i).R.f : ℝ) ≤ ((Fm.D x i).R.rS : ℝ) := le_trans hlogf hs
    unfold cF lg2f
    have hf0 : ((Fm.D x i).R.f : ℝ) ≠ 0 := ne_of_gt (by linarith)
    push_cast
    rw [Real.logb, Real.log_mul two_ne_zero hf0]
    have hq : (Real.log 2 + Real.log ((Fm.D x i).R.f : ℝ)) / Real.log 2 ≤ 1 + 2 * ((Fm.D x i).R.rS : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hr1p : (0 : ℝ) < ((Fm.D x i).R.rS : ℝ) + 1 := by linarith
  have hE1 : pairCountExponent (Fm.D x i) c (Fm.D x i).R.k =
      c * (((Fm.D x i).R.k : ℝ) + (Fm.D x i).R.m) * (Fm.D x i).R.m + c * cF (Fm.D x i).R.f := rfl
  have hbound := rows_q_bound (c := c) hmr (by linarith) hk3 (by linarith) hcf ha2
  obtain ⟨hTa, hTb, hTc⟩ := hT x hx i u u'
  obtain ⟨-, -, h23b, -, -, h24b, -, h26⟩ := hAmx x e4 i
  refine rows_RowsND_record (Y x hx i u u') (δ := 1) (δm := 1)
    (q := ⌈(((Fm.D x i).R.rS : ℝ) + 1) * (4 * (c * (Fm.D x i).R.k) + 4 * pairCountExponent (Fm.D x i) c (Fm.D x i).R.k +
      4 * (c * ((Fm.D x i).R.rS : ℝ) ^ 2) + C2 * ((Fm.D x i).R.m : ℝ) ^ 2 / 2 +
      12 * (((Fm.D x i).R.rS : ℝ) + 1) ^ 2)⌉₊)
    { hH := hH
      hC3 := h20x x e1 i u u'
      hHH := rows_stHH_mono hc27 (by linarith) (h27x x e2 i u u')
      hV := rows_stVol_mono (Y x hx i u u') hcV (by linarith) (hVx x e3 i hx u u')
      hDEC := h26
      ha := h10a x i
      hb := h10bx x e7 i
      hp := h23b
      hpp := h24b
      h6 := h6x x e5 i
      hδ := zero_le_one
      hThA := h14 x i u u'
      hT := hTa
      hG0 := hTb
      hE := hTc
      hc := by linarith
      hCh := hCh
      hdim := rows_dim_pos (Y x hx i u u') hH0 (h8x x e6 i u u' hH)
      hq := ?_ } le_rfl hcC hC1 hCsq ?_
  · by_cases h0 : 0 ≤ (((Fm.D x i).R.rS : ℝ) + 1) * (4 * (c * (Fm.D x i).R.k) +
        4 * pairCountExponent (Fm.D x i) c (Fm.D x i).R.k + 4 * (c * ((Fm.D x i).R.rS : ℝ) ^ 2) +
        C2 * ((Fm.D x i).R.m : ℝ) ^ 2 / 2 + 12 * (((Fm.D x i).R.rS : ℝ) + 1) ^ 2)
    · have hcl := Nat.ceil_lt_add_one h0
      rw [hE1] at hcl ⊢
      linarith
    · rw [Nat.ceil_eq_zero.mpr (le_of_lt (not_le.mp h0))]
      push_cast
      exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
  · rw [le_div_iff₀ hr1p]
    have := Nat.le_ceil ((((Fm.D x i).R.rS : ℝ) + 1) * (4 * (c * (Fm.D x i).R.k) +
      4 * pairCountExponent (Fm.D x i) c (Fm.D x i).R.k + 4 * (c * ((Fm.D x i).R.rS : ℝ) ^ 2) +
      C2 * ((Fm.D x i).R.m : ℝ) ^ 2 / 2 + 12 * (((Fm.D x i).R.rS : ℝ) + 1) ^ 2))
    linarith
end Formalism.MainNotions.BridgeLemma₂
