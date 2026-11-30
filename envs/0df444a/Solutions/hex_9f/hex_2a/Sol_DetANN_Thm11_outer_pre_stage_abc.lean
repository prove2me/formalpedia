-- Prove2me | solution 1 for DetANN.Thm11.outer_pre_stage_abc
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T10:09:25.427053+00:00
-- url     : https://prove2.me/submissions/f6307c96-40d4-48ca-8bcc-950a0155fc80

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy
import Theorems.hex_af.hex_95.Thm_DetANN_Thm11_outer_pre_phase_b
import Theorems.hex_c5.hex_d8.Thm_DetANN_Thm11_outer_pre_phase_c
import Theorems.hex_2b.hex_e5.Thm_DetANN_Thm11_outer_pre_stage_ar

namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.HPIM.QP
end DetANN.HPIM.QP
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32

-- ===== QP_Work =====
open PNormReg PNormRegLib SmaleNinth

namespace DetANN.HPIM.QP

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (a b : ℕ) :
    run P s ω (a + b) = run P (run P s ω a) ω b := by
  simp only [run]; rw [add_comm, Function.iterate_add_apply]

end DetANN.HPIM.QP

-- ===== T32_Assembly =====
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP

lemma flat_getD' (m : ℕ) : ∀ (N : ℕ) (Y : Fin N → Fin m → ℝ) (g : ℕ) (hg : g < N) (j : ℕ) (hj : j < m),
    (List.ofFn fun i => List.ofFn (Y i)).flatten.getD (g * m + j) 0 = Y ⟨g, hg⟩ ⟨j, hj⟩ := by
  intro N
  induction N with
  | zero => intro Y g hg; omega
  | succ N ih =>
    intro Y g hg j hj
    rw [List.ofFn_succ, List.flatten_cons]
    rcases g with _ | g
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_ofFn]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp; nlinarith)]
      simp only [List.length_ofFn]
      have := ih (fun i => Y i.succ) g (by omega) j hj
      rw [show (g + 1) * m + j - m = g * m + j by rw [Nat.add_mul]; omega, this]
      rfl

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

lemma inp_im0 : (inputState Y δ).integerMemory 0 = N := by
  simp [inputState, PNormReg.initState]

lemma inp_im1 : (inputState Y δ).integerMemory 1 = m := by
  simp [inputState, PNormReg.initState]

lemma inp_mem0 : (inputState Y δ).core.mem 0 = δ := by
  simp [inputState, PNormReg.initState]

lemma inp_pts (g : Fin N) (j : Fin m) :
    (inputState Y δ).core.mem (1 + (g : ℤ) * m + j) = Y g j := by
  have hz : (1 + (g : ℤ) * m + j) = ((g * m + j + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [inputState, PNormReg.initState]
  rw [if_pos (by positivity), hz, Int.toNat_natCast, List.getD_cons_succ]
  exact flat_getD' m N (fun i j => Y i j) g g.isLt j j.isLt

end Input

end DetANN.Supplement.Thm32

-- ===== T11_RelocF =====
open PNormReg PNormRegLib SmaleNinth DetANN

namespace T11RelocFAux

lemma run_add (P : Program) (s : State) (ω : ℕ → Bool) (t u : ℕ) :
    run P s ω (t + u) = run P (run P s ω u) ω t := by
  simp only [run, Function.iterate_add_apply]

end T11RelocFAux

-- ===== T11_PreR =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

section Input

variable {m N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin m)) (δ : ℝ)

lemma inp_len : (List.ofFn fun i : Fin N => List.ofFn fun j : Fin m => Y i j).flatten.length = N * m := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

lemma inp_mem_neg (z : ℤ) (hz : z < 0) : (inputState Y δ).core.mem z = 0 := by
  simp [inputState, PNormReg.initState, not_le.2 hz]

lemma inp_mem_big (z : ℤ) (hz : ((N * m : ℕ) : ℤ) < z) : (inputState Y δ).core.mem z = 0 := by
  simp only [inputState, PNormReg.initState]
  rw [if_pos (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((N * m + 1 + j : ℕ) : ℤ) := ⟨(z - (N * m : ℕ) - 1).toNat, by omega⟩
  rw [Int.toNat_natCast, show N * m + 1 + j = (N * m + j) + 1 by ring, List.getD_cons_succ]
  exact List.getD_eq_default _ _ (by rw [inp_len]; omega)

lemma inp_im_out (z : ℤ) (h0 : z ≠ 0) (h1 : z ≠ 1) : (inputState Y δ).integerMemory z = 0 := by
  simp only [inputState, PNormReg.initState]
  split_ifs with hz
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = ((j + 2 : ℕ) : ℤ) := ⟨(z - 2).toNat, by omega⟩
    rw [Int.toNat_natCast]; simp
  · rfl

end Input

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_Blocks =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

/-- A data cell seen from window `v` is one of its own data cells. -/
lemma svall_local (b0 R3 : ℤ) (M dp n : ℕ) (hnM : ((n * M : ℕ) : ℤ) ≤ R3) (v : ℕ) (z : ℤ) (hz : |z| ≤ R3)
    (h : SvAll b0 (2 * R3 + 1) M dp n (b0 + (v : ℤ) * (2 * R3 + 1) + z)) :
    ∃ i : ℕ, i < n ∧ ∃ c : ℕ, c < M ∧ z = 1 + (i : ℤ) * M + c := by
  obtain ⟨i, hi, v', -, h1, h2⟩ := h
  have hz' := abs_le.1 hz
  have hR0 : 0 ≤ R3 := le_trans (abs_nonneg z) hz
  have hiM : ((i : ℤ) + 1) * M ≤ ((n * M : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  rcases lt_trichotomy v' v with hv | rfl | hv
  · exfalso
    have := mul_le_mul_of_nonneg_right (show (v' : ℤ) + 1 ≤ v by exact_mod_cast hv)
      (show (0 : ℤ) ≤ 2 * R3 + 1 by linarith)
    nlinarith
  · refine ⟨i, hi, (z - 1 - i * M).toNat, ?_, ?_⟩
    · have : z - 1 - i * M < M := by linarith
      omega
    · have : 0 ≤ z - 1 - i * M := by linarith
      rw [Int.toNat_of_nonneg this]; ring
  · exfalso
    have := mul_le_mul_of_nonneg_right (show (v : ℤ) + 1 ≤ v' by exact_mod_cast hv)
      (show (0 : ℤ) ≤ 2 * R3 + 1 by linarith)
    have : (0 : ℤ) ≤ (i : ℤ) * M := by positivity
    nlinarith

/-- **A window agrees with `inputState Y δ`.** -/
lemma inner_window {n M : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin M)) (δ : ℝ) (dp : ℕ) (b0 R3 : ℤ)
    (hnM : ((n * M : ℕ) : ℤ) ≤ R3) (hM2 : 1 ≤ R3) (mem : ℤ → ℝ) (im : ℤ → ℤ) (v : ℕ) (hv : v < dp)
    (hhd : mem (b0 + (v : ℤ) * (2 * R3 + 1)) = δ) (hi0 : im (b0 + (v : ℤ) * (2 * R3 + 1)) = n)
    (hi1 : im (b0 + (v : ℤ) * (2 * R3 + 1) + 1) = M)
    (hdata : ∀ (i : Fin n) (c : Fin M), mem (b0 + (v : ℤ) * (2 * R3 + 1) + (1 + (i : ℤ) * M) + (c : ℕ)) = Y i c)
    (hzm : ∀ z, |z| ≤ R3 → z ≠ 0 → ¬ SvAll b0 (2 * R3 + 1) M dp n (b0 + (v : ℤ) * (2 * R3 + 1) + z) →
      mem (b0 + (v : ℤ) * (2 * R3 + 1) + z) = 0)
    (hzi : ∀ z, |z| ≤ R3 → z ≠ 0 → z ≠ 1 → im (b0 + (v : ℤ) * (2 * R3 + 1) + z) = 0) :
    ∀ z, |z| ≤ R3 → mem (b0 + (v : ℤ) * (2 * R3 + 1) + z) = (inputState Y δ).core.mem z ∧
      im (b0 + (v : ℤ) * (2 * R3 + 1) + z) = (inputState Y δ).integerMemory z := by
  intro z hz
  set B := b0 + (v : ℤ) * (2 * R3 + 1) with hB
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy z 0 with hneg | rfl | hpos
    · rw [inp_mem_neg _ _ z hneg]
      exact hzm z hz (by omega) (fun hs => by
        obtain ⟨i, -, c, -, e⟩ := svall_local b0 R3 M dp n hnM v z hz hs
        have : (0 : ℤ) ≤ (i : ℤ) * M := by positivity
        omega)
    · rw [add_zero, hhd, inp_mem0]
    · by_cases hS : SvAll b0 (2 * R3 + 1) M dp n (B + z)
      · obtain ⟨i, hi, c, hc, e⟩ := svall_local b0 R3 M dp n hnM v z hz hS
        have := hdata ⟨i, hi⟩ ⟨c, hc⟩
        simp only at this
        rw [e, show B + (1 + (i : ℤ) * M + c) = B + (1 + (i : ℤ) * M) + (c : ℕ) by ring, this,
          show (1 : ℤ) + (i : ℤ) * M + c = 1 + ((⟨i, hi⟩ : Fin n) : ℕ) * (M : ℤ) + ((⟨c, hc⟩ : Fin M) : ℕ) by rfl,
          inp_pts]
      · rw [hzm z hz (by omega) hS]
        -- `z` is past the data: otherwise it would be a data cell
        by_contra hne
        have hle : z ≤ ((n * M : ℕ) : ℤ) := by
          by_contra hgt; push Not at hgt; exact hne (inp_mem_big _ _ z hgt).symm
        apply hS
        obtain ⟨w, rfl⟩ : ∃ w : ℕ, z = 1 + w := ⟨(z - 1).toNat, by omega⟩
        have hw : w < n * M := by push_cast at hle; omega
        have hM0 : 0 < M := by
          rcases Nat.eq_zero_or_pos M with h | h
          · subst h; simp at hw
          · exact h
        have hlt : w / M < n := (Nat.div_lt_iff_lt_mul hM0).2 hw
        have e : w / M * M + w % M = w := Nat.div_add_mod' w M
        have hm : w % M < M := Nat.mod_lt w hM0
        have e' : ((w / M : ℕ) : ℤ) * M + ((w % M : ℕ) : ℤ) = w := by exact_mod_cast e
        have hm' : ((w % M : ℕ) : ℤ) < M := by exact_mod_cast hm
        have hr0 : (0 : ℤ) ≤ ((w % M : ℕ) : ℤ) := by positivity
        refine ⟨w / M, hlt, v, hv, ?_, ?_⟩
        · rw [hB]; linarith
        · rw [hB]; linarith
  · by_cases e0 : z = 0
    · subst e0; rw [add_zero, hi0, inp_im0]
    by_cases e1 : z = 1
    · subst e1; rw [hi1, inp_im1]
    rw [hzi z hz e0 e1, inp_im_out _ _ z e0 e1]

end DetANN.Thm11

-- ===== T11_PreB =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

lemma le_clogR (B : ℝ) : B ≤ (2 ^ clogR B : ℕ) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈B⌉₊
  exact (Nat.le_ceil _).trans (by exact_mod_cast h)

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

end DetANN.Thm11

-- ===== T11_ABCAux =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN

lemma Jw_lt (k : ℕ) (ε : ℝ) (v w : ℕ) : Jw k ε v w < 2 ^ k := by
  unfold Jw; split_ifs <;> simp

lemma Jw_eq (k : ℕ) (ε : ℝ) (v : Fin (2 ^ k)) (w : Fin (16 ^ walkLen ε)) :
    Jw k ε v w = (annTuples k ε v (finFunctionFinEquiv.symm w) : ℕ) := by
  unfold Jw; rw [dif_pos ⟨v.isLt, w.isLt⟩]

lemma innerPts_apply (n k d L W16 : ℕ) (ξ : Fin L → Fin (2 ^ k) → Bool) (J : ℕ → ℕ → ℕ)
    (x : ℕ → ℕ → ℝ) (v : ℕ) (i : Fin n) (c : Fin (W16 * L)) :
    innerPts n k d L W16 ξ J x v i c = sbN k L ξ (padZ k d (x i)) (J v ((c : ℕ) / L)) ((c : ℕ) % L) := rfl

/-- Two cells of the windows at offsets `z` and `e ∈ {0, 1}` coincide only when `z = e`. -/
lemma blk_eq (b0 R3 : ℤ) (hR : 1 ≤ R3) (v v' : ℕ) (z e : ℤ) (hz : |z| ≤ R3) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (h : b0 + (v : ℤ) * (2 * R3 + 1) + z = b0 + (v' : ℤ) * (2 * R3 + 1) + e) : z = e := by
  have hz' := abs_le.1 hz
  rcases lt_trichotomy v v' with hv | rfl | hv
  · have := mul_le_mul_of_nonneg_right (show (v : ℤ) + 1 ≤ v' by exact_mod_cast hv)
      (show (0 : ℤ) ≤ 2 * R3 + 1 by linarith)
    nlinarith
  · linarith
  · have := mul_le_mul_of_nonneg_right (show (v' : ℤ) + 1 ≤ v by exact_mod_cast hv)
      (show (0 : ℤ) ≤ 2 * R3 + 1 by linarith)
    nlinarith

/-- **The inner data fits:** `n M < R₃`. -/
lemma nM_le_R3 (Cb K Cp n M X3 : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hCp : 1 ≤ Cp) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    ((n * M : ℕ) : ℤ) + 1 ≤ ((n + M + X3 + 1 : ℕ) : ℤ) * 2 ^ (2 ^ cB Cb K Cp n M δ) := by
  have hx : ((n * M : ℕ) : ℝ) ≤ xB Cb K Cp n M δ := by
    unfold xB
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hCR : (1 : ℝ) ≤ Cp := by exact_mod_cast hCp
    have ha : (n : ℝ) ≤ n / δ := by rw [le_div_iff₀ hδ]; nlinarith
    have h1 : (0 : ℝ) ≤ (Cp : ℝ) * ((((n : ℝ) + M) * (n / δ)) ^ K * ((Cb : ℝ) / δ) ^ (M * K)) := by positivity
    push_cast at h1 ⊢
    have hb : (n : ℝ) * M ≤ M * M * (n / δ) * (n / δ) * Cp := by
      have : (1 : ℝ) ≤ n / δ := le_trans hnR ha
      have e1 : (n : ℝ) * M ≤ M * (n / δ) := by nlinarith
      have e2 : M * (n / δ) ≤ M * M * (n / δ) * (n / δ) := by
        have hMa : (1 : ℝ) ≤ M * (n / δ) := one_le_mul_of_one_le_of_one_le hMR this
        calc (M : ℝ) * (n / δ) = M * (n / δ) * 1 := by ring
          _ ≤ M * (n / δ) * (M * (n / δ)) := mul_le_mul_of_nonneg_left hMa (by positivity)
          _ = M * M * (n / δ) * (n / δ) := by ring
      have e3 : M * M * (n / δ) * (n / δ) ≤ M * M * (n / δ) * (n / δ) * Cp := by
        have : (0 : ℝ) ≤ M * M * (n / δ) * (n / δ) := by positivity
        nlinarith
      linarith
    linarith
  have h2 : n * M ≤ 2 ^ cB Cb K Cp n M δ := by
    have := le_trans hx (le_clogR _); exact_mod_cast this
  have h3 : n * M < 2 ^ (2 ^ cB Cb K Cp n M δ) := lt_of_le_of_lt h2 Nat.lt_two_pow_self
  have h4 : ((n * M : ℕ) : ℤ) + 1 ≤ ((2 ^ (2 ^ cB Cb K Cp n M δ) : ℕ) : ℤ) := by exact_mod_cast h3
  have hY : (1 : ℤ) ≤ ((n + M + X3 + 1 : ℕ) : ℤ) := by push_cast; omega
  have hp : (0 : ℤ) ≤ 2 ^ (2 ^ cB Cb K Cp n M δ) := by positivity
  push_cast at h4 ⊢; nlinarith

/-- The sign cells and one `ev` budget fit in `R_T`. -/
lemma signs_in_RT (L k J t n : ℕ) (Y : ℤ) (hY : 1 ≤ Y) (hL : 1 ≤ L) (h : t + (n + 1) * TE L k ≤ 2 ^ J) :
    ((L + 1) * 2 ^ k : ℕ) ≤ Y * 2 ^ (2 ^ J) := by
  have h1 : (L + 1) * 2 ^ k ≤ TE L k := by
    unfold TE
    have a1 : (L + 1) * 2 ^ k ≤ L * 2 ^ k * 2 := by nlinarith [Nat.one_le_two_pow (n := k)]
    have a2 : L * 2 ^ k ≤ L * 2 ^ k * (1 + k) := Nat.le_mul_of_pos_right _ (by omega)
    calc (L + 1) * 2 ^ k ≤ L * 2 ^ k * 2 := a1
      _ ≤ L * 2 ^ k * (1 + k) * 82 := Nat.mul_le_mul a2 (by norm_num)
      _ = 82 * (L * 2 ^ k * (1 + k)) := by ring
  have h2 : TE L k ≤ 2 ^ J := le_trans (by nlinarith) h
  have h3 : (L + 1) * 2 ^ k < 2 ^ (2 ^ J) := lt_of_le_of_lt (le_trans h1 h2) Nat.lt_two_pow_self
  have h4 : (((L + 1) * 2 ^ k : ℕ) : ℤ) ≤ ((2 ^ (2 ^ J) : ℕ) : ℤ) := by exact_mod_cast h3.le
  have hp : (0 : ℤ) ≤ 2 ^ (2 ^ J) := by positivity
  push_cast at h4 ⊢; nlinarith

end DetANN.Thm11

-- ===== T11_Digits =====
namespace DetANN.Thm11

section Walk

variable {V : Type} (nbr : V → Fin 16 → V)

lemma wIter_shift (w : ℕ → Fin 16) : ∀ ℓ v, wIter nbr w (ℓ + 1) v = wIter nbr (fun j => w (j + 1)) ℓ (nbr v (w 0)) := by
  intro ℓ
  induction ℓ with
  | zero => intro v; rfl
  | succ ℓ ih => intro v; simp only [wIter] at *; rw [ih]

lemma walkEnd_eq_wIter : ∀ (ℓ : ℕ) (v : V) (w : Fin ℓ → Fin 16) (w' : ℕ → Fin 16),
    (∀ j : Fin ℓ, w' j = w j) → walkEnd nbr ℓ v w = wIter nbr w' ℓ v := by
  intro ℓ
  induction ℓ with
  | zero => intro v w w' _; rfl
  | succ ℓ ih =>
    intro v w w' h
    rw [wIter_shift, show w' 0 = w 0 from h 0]
    show walkEnd nbr ℓ (nbr v (w 0)) (Fin.tail w) = _
    exact ih _ _ _ (fun j => by rw [show ((j : ℕ) + 1) = ((j.succ : Fin (ℓ + 1)) : ℕ) from rfl, h j.succ]; rfl)

end Walk

end DetANN.Thm11

-- ===== T11_PreA4 =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

omit hE in
/-- The walk table in the form of `OuterStored`. -/
lemma walk_table (k : ℕ) (ε : ℝ) (wB : ℤ) (s : State) (hA : AllW s k (walkLen ε) wB (2 ^ k))
    (v : Fin (2 ^ k)) (w : Fin (16 ^ walkLen ε)) :
    s.integerMemory (wB + ((v : ℕ) * 16 ^ walkLen ε + w : ℕ)) =
      ((annTuples k ε v (finFunctionFinEquiv.symm w) : ℕ) : ℤ) := by
  have := hA v v.isLt v.isLt w w.isLt
  rw [show wB + (((v : ℕ) * 16 ^ walkLen ε + w : ℕ) : ℤ) = wB + (((v : ℕ) * 16 ^ walkLen ε : ℕ) : ℤ) + (w : ℕ) by
    push_cast; ring, this]
  unfold annTuples
  rw [walkEnd_eq_wIter (lemma71Nbr k) (walkLen ε) v (finFunctionFinEquiv.symm w) (digw w)
    (fun j => Fin.ext (by simp [digw, dig]))]

end DetANN.Thm11

-- ===== T11_Uses =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.Supplement.Thm32

lemma usesBelow_app {A B : Program} {nR nQ : ℕ} (hA : UsesBelow A nR nQ) (hB : UsesBelow B nR nQ) :
    UsesBelow (A ++ B) nR nQ :=
  fun ins h => (List.mem_append.1 h).elim (hA ins) (hB ins)

lemma ub_fw (off : ℕ) : UsesBelow (fw off) 5 22 := by
  intro ins hins; unfold fw at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_evA (off : ℕ) : UsesBelow (evA off) 5 22 := by
  intro ins hins; unfold evA at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_evB (off : ℕ) : UsesBelow (evB off) 5 22 := by
  intro ins hins; unfold evB at hins
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  repeat' rcases hins with rfl | hins
  all_goals simp [InstrOK]

lemma ub_ev (off : ℕ) : UsesBelow (ev off) 5 22 := by
  unfold ev; exact usesBelow_app (usesBelow_app (ub_evA off) (ub_fw _)) (ub_evB off)

end DetANN.Thm11

-- ===== T11_PreABC =====
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.QP DetANN.Supplement.Thm32

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

set_option maxHeartbeats 8000000 in
/-- **Phases A–C.** -/
lemma outer_pre_stage_abc (hCp : 1 ≤ Cp) (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (hP : Function.Injective P) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (u t m : ℕ) (wB bT RT R3 : ℤ),
      RT = RTA c0 n d ε ∧
      R3 = ((n + 16 ^ walkLen ε * 2 ^ m + X3 + 1 : ℕ) : ℤ) *
        2 ^ (2 ^ cB Cb K Cp n (16 ^ walkLen ε * 2 ^ m) (ε * (1 / 100))) ∧
      u ≤ TA c0 n d ε + 2 * t + TB Cb K Cp n (dpOf d) (16 ^ walkLen ε) (2 ^ m) (ε * (1 / 100)) +
        (n * Bpt (Nat.clog 2 d) (2 ^ m) (16 ^ walkLen ε) + 1) ∧
      t + (n + 1) * TE (2 ^ m) (Nat.clog 2 d) ≤ 2 ^ JA c0 n d ε ∧
      ((c0 : ℝ) * (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d) : ℝ) ≤ 2 ^ m * (tauOf ε * tauOf ε)) ∧
      (∀ m' : ℕ, m' < m → 2 ^ m' * (tauOf ε * tauOf ε) <
        (c0 : ℝ) * (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d) : ℝ)) ∧
      (run Q (inputState P ε) detTape u).core.pc = 1578 ∧ (run Q (inputState P ε) detTape u).halted = false ∧
      (run Q (inputState P ε) detTape u).work = u ∧
      -- pointers
      (run Q (inputState P ε) detTape u).core.ptrs 0 = 0 ∧ (run Q (inputState P ε) detTape u).core.ptrs 1 = 1 ∧
      (run Q (inputState P ε) detTape u).core.ptrs 2 = 2 ∧ (run Q (inputState P ε) detTape u).core.ptrs 3 = n ∧
      (run Q (inputState P ε) detTape u).core.ptrs 4 = d ∧
      (run Q (inputState P ε) detTape u).core.ptrs 5 = ((dpOf d : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 7 = walkLen ε ∧
      (run Q (inputState P ε) detTape u).core.ptrs 8 = ((16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 15 = 64 ∧ (run Q (inputState P ε) detTape u).core.ptrs 36 = wB ∧
      (run Q (inputState P ε) detTape u).core.ptrs 40 = wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 46 = bT ∧
      (run Q (inputState P ε) detTape u).core.ptrs 51 = ((2 ^ m : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 52 = ((16 ^ walkLen ε * 2 ^ m : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).core.ptrs 57 = bT + RT + R3 + 1 ∧
      (run Q (inputState P ε) detTape u).core.ptrs 58 = 2 * R3 + 1 ∧
      -- the inner windows
      (∀ v : ℕ, v < dpOf d → ∀ z, |z| ≤ R3 →
        (run Q (inputState P ε) detTape u).core.mem (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) =
          (inputState (innerPts n (Nat.clog 2 d) d (2 ^ m) (16 ^ walkLen ε)
            (gSigns (Nat.clog 2 d) (tauOf ε) (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d))
              (diffSet (Nat.clog 2 d) P) (2 ^ m)) (Jw (Nat.clog 2 d) ε) (xin P ε) v) (ε * (1 / 100))).core.mem z ∧
        (run Q (inputState P ε) detTape u).integerMemory (bT + RT + R3 + 1 + (v : ℤ) * (2 * R3 + 1) + z) =
          (inputState (innerPts n (Nat.clog 2 d) d (2 ^ m) (16 ^ walkLen ε)
            (gSigns (Nat.clog 2 d) (tauOf ε) (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d))
              (diffSet (Nat.clog 2 d) P) (2 ^ m)) (Jw (Nat.clog 2 d) ε) (xin P ε) v) (ε * (1 / 100))).integerMemory z) ∧
      -- the window `W_T`
      (run Q (inputState P ε) detTape u).integerMemory bT = ((2 ^ m : ℕ) : ℤ) ∧
      (run Q (inputState P ε) detTape u).integerMemory (bT + 1) = ((2 ^ Nat.clog 2 d : ℕ) : ℤ) ∧
      (∀ (ℓ : Fin (2 ^ m)) (r : Fin (2 ^ Nat.clog 2 d)),
        (run Q (inputState P ε) detTape u).core.mem
            (bT + (-(2 ^ Nat.clog 2 d : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ Nat.clog 2 d + r))) =
          signOf (gSigns (Nat.clog 2 d) (tauOf ε) (momentOrder (diffSet (Nat.clog 2 d) P).card (2 ^ Nat.clog 2 d))
            (diffSet (Nat.clog 2 d) P) (2 ^ m) ℓ r)) ∧
      (∀ r : ℕ, d ≤ r → r < 2 ^ Nat.clog 2 d → (run Q (inputState P ε) detTape u).core.mem (bT + (-1 - (r : ℤ))) = 0) ∧
      (∀ z, |z| ≤ RT → |(run Q (inputState P ε) detTape u).integerMemory (bT + z)| ≤
        ((n : ℤ) + (dpOf d : ℕ) + 3) * 2 ^ t * 2 ^ (n * TE (2 ^ m) (Nat.clog 2 d))) ∧
      ((n : ℤ) + (dpOf d : ℕ) + 3) * 2 ^ t * 2 ^ (n * TE (2 ^ m) (Nat.clog 2 d)) * 2 ^ TE (2 ^ m) (Nat.clog 2 d) ≤ RT ∧
      -- tables, input, parameters
      (∀ i : ℕ, i < n → (run Q (inputState P ε) detTape u).integerMemory (64 + i) = 1 + (i : ℤ) * d) ∧
      (∀ (v : Fin (2 ^ Nat.clog 2 d)) (w : Fin (16 ^ walkLen ε)),
        (run Q (inputState P ε) detTape u).integerMemory (wB + ((v : ℕ) * 16 ^ walkLen ε + w : ℕ)) =
          ((annTuples (Nat.clog 2 d) ε v (finFunctionFinEquiv.symm w) : ℕ) : ℤ)) ∧
      (∀ j : ℕ, j < dpOf d → (run Q (inputState P ε) detTape u).integerMemory
        (wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + j) = (j : ℤ) * ((2 ^ m : ℕ) : ℤ)) ∧
      (∀ (i : Fin n) (c : Fin d), (run Q (inputState P ε) detTape u).core.mem (1 + ((i : ℕ) * d + c : ℕ)) = P i c) ∧
      (run Q (inputState P ε) detTape u).integerMemory 0 = n ∧
      (run Q (inputState P ε) detTape u).integerMemory 1 = d ∧
      -- geometry
      64 + (n : ℤ) ≤ wB ∧ wB + ((dpOf d * 16 ^ walkLen ε : ℕ) : ℤ) + ((dpOf d : ℕ) : ℤ) ≤ bT - RT ∧
      1 + ((n * d : ℕ) : ℤ) ≤ bT - RT ∧ 0 ≤ RT ∧ 1 ≤ R3 ∧ ((n * (16 ^ walkLen ε * 2 ^ m) : ℕ) : ℤ) ≤ R3 := by
  set s0 := inputState P ε with hs0
  set k := Nat.clog 2 d with hk
  obtain ⟨u1, t, m, wB, hu1, htT, a1, a2, a3, p0', p1', p2', p3', p4', p5', p6', p7', p8', p15', p36', p40', p45',
    p46', r0', r2', r4', hP200, hR200, hq, hmin, aWin, aRB, aW, hnb⟩ :=
    outer_pre_stage_ar Q c0 Cb K Cp X3 hE n d hn hd hdn P hP ε hε hε1
  set s1 := run Q s0 detTape u1 with hs1
  set ℓ := walkLen ε with hℓ
  set W16 := 16 ^ ℓ with hW16
  set L := 2 ^ m with hLdef
  set M := W16 * L with hM
  set δ := ε * (1 / 100) with hδ
  set τ := tauOf ε with hτ
  set RT := RTA c0 n d ε with hRT
  set dp := dpOf d with hdp
  set wLB : ℤ := wB + ((dp * W16 : ℕ) : ℤ) with hwLB
  obtain ⟨bT, hbT⟩ : ∃ b, s1.core.ptrs 46 = b := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := aWin bT hbT
  -- geometry of `W_T`
  have hYt : (1 : ℤ) ≤ (n : ℤ) + (dp : ℕ) + 3 := by have : (0 : ℤ) ≤ ((dp : ℕ) : ℤ) := by positivity
                                                    (first | omega | linarith)
  have hRT0 : 0 ≤ RT := by rw [hRT]; unfold RTA; positivity
  have hbRT : bT - RT = max (wLB + ((dp : ℕ) : ℤ)) (1 + n * d) + 1 := by rw [← hbT, p46']; ring
  have hlow1 : 1 + ((n * d : ℕ) : ℤ) ≤ bT - RT := by
    rw [hbRT]; have := le_max_right (wLB + ((dp : ℕ) : ℤ)) (1 + n * d); push_cast; (first | omega | linarith)
  have hlow2 : wLB + ((dp : ℕ) : ℤ) < bT - RT := by
    rw [hbRT]; have := le_max_left (wLB + ((dp : ℕ) : ℤ)) (1 + n * d); (first | omega | linarith)
  have hW0 : (0 : ℤ) ≤ ((dp * W16 : ℕ) : ℤ) := by positivity
  have hdp0 : (0 : ℤ) ≤ ((dp : ℕ) : ℤ) := by positivity
  -- the inner radius
  set c := cB Cb K Cp n M δ with hc
  set Y3 : ℤ := ((n + M + X3 + 1 : ℕ) : ℤ) with hY3
  set R3 : ℤ := Y3 * 2 ^ (2 ^ c) with hR3
  set S : ℤ := 2 * R3 + 1 with hS
  set b0 : ℤ := bT + RT + R3 + 1 with hb0
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; (first | omega | linarith)
  have hnM := nM_le_R3 Cb K Cp n M X3 δ hδ0 hδ1 hCp (by omega) hM1
  rw [← hc, ← hY3, ← hR3] at hnM
  have hR31 : 1 ≤ R3 := by have : (0 : ℤ) ≤ ((n * M : ℕ) : ℤ) := by positivity
                           (first | omega | linarith)
  have hnM' : ((n * M : ℕ) : ℤ) ≤ R3 := by (first | omega | linarith)
  have hlow2' : wB + ((dp * W16 : ℕ) : ℤ) + ((dp : ℕ) : ℤ) < bT - RT := hlow2
  have edp : dp = 2 ^ k := rfl
  have hb0RT : bT + RT < b0 - R3 := by rw [hb0]; (first | omega | linarith)
  -- phase B
  obtain ⟨u2, hu2, b1, b2, b3, b9, b23, b44, b51, b52, b57, b58, b60, bLT, bH, bF⟩ :=
    outer_pre_phase_b Q c0 Cb K Cp X3 hE n dp W16 L δ bT RT wLB hRT0 (by (first | omega | linarith)) s1 a1 a2 p0' p1' p2' p3' p5' p8' p40' p45'
      hbT w1 r4'
  set s2 := run Q s1 detTape u2 with hs2
  rw [← hM, ← hc, ← hY3, ← hR3] at b57 b58 bH bF
  rw [show 2 * R3 + 1 = S from rfl] at b58 bH bF
  rw [show bT + RT + R3 + 1 = b0 from rfl] at b57 bH bF
  have Q2 : ∀ y, y ∉ BP → s2.core.ptrs y = s1.core.ptrs y := bF.1
  -- frames of B, read off
  have notHdM : ∀ z, z < b0 → ¬ HdMem b0 S dp z := by
    rintro z hz ⟨v', -, rfl⟩
    have : (0 : ℤ) ≤ (v' : ℤ) * S := by positivity
    (first | omega | linarith)
  have notHdI : ∀ z, z < b0 → ¬ HdIM b0 S dp z := by
    rintro z hz ⟨v', -, h | h⟩ <;>
    · have : (0 : ℤ) ≤ (v' : ℤ) * S := by positivity
      (first | omega | linarith)
  have BM : ∀ z, z < b0 → s2.core.mem z = s1.core.mem z := fun z hz => bF.2.2.1 z (notHdM z hz)
  have BI : ∀ z, z < b0 → ¬ (wLB ≤ z ∧ z < wLB + dp) → s2.integerMemory z = s1.integerMemory z :=
    fun z hz h => bF.2.2.2 z (by rintro (h' | h'); exacts [h h', notHdI z hz h'])
  -- the walk table on `s2`
  have hW2 : ∀ v < 2 ^ k, ∀ w < W16, s2.integerMemory (wB + ((v * W16 + w : ℕ) : ℤ)) = Jw k ε v w := by
    intro v hv w hw
    have hlt : v * W16 + w < dp * W16 := by
      have := Nat.mul_le_mul_right W16 (show v + 1 ≤ dp from hv); rw [add_mul, one_mul] at this; omega
    have hz : wB + ((v * W16 + w : ℕ) : ℤ) < wLB := by
      have : ((v * W16 + w : ℕ) : ℤ) < ((dp * W16 : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [hwLB]; (first | omega | linarith)
    rw [BI _ (by (first | omega | linarith)) (by rintro ⟨h, -⟩; (first | omega | linarith)), Jw_eq k ε ⟨v, hv⟩ ⟨w, hw⟩]
    exact walk_table k ε wB s1 aW ⟨v, hv⟩ ⟨w, hw⟩
  -- the bound of `W_T`
  set Y0 : ℤ := ((n : ℤ) + (dp : ℕ) + 3) * 2 ^ t with hY0
  have hY02 : 2 ≤ Y0 := by
    have h1 : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℤ) ≤ (n : ℤ) + (dp : ℕ) + 3 := by (first | omega | linarith)
    have h3 : (n : ℤ) + (dp : ℕ) + 3 ≤ ((n : ℤ) + (dp : ℕ) + 3) * 2 ^ t :=
      le_mul_of_one_le_right (by linarith only [h2]) h1
    rw [hY0]; exact h2.trans h3
  have hRbig : Y0 * 2 ^ (n * TE L k) * 2 ^ TE L k ≤ RT := by
    rw [hY0, hRT]; unfold RTA
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by (first | omega | linarith))
    apply pow_le_pow_right₀ (by norm_num)
    have := htT; rw [add_mul, one_mul] at this; omega
  have hR : Y0 * 2 ^ (n * TE L k) ≤ RT := by
    have : Y0 * 2 ^ (n * TE L k) ≤ Y0 * 2 ^ (n * TE L k) * 2 ^ TE L k := by
      have h1 : (1 : ℤ) ≤ 2 ^ TE L k := one_le_pow₀ (by norm_num)
      have h0 : (0 : ℤ) ≤ Y0 * 2 ^ (n * TE L k) := mul_nonneg (by linarith only [hY02]) (by positivity)
      exact le_mul_of_one_le_right h0 h1
    (first | omega | linarith)
  -- phase C
  obtain ⟨u3, hu3, c1, c2, c3, cP, cR, cD, cM, cI, cS, cZ, cIL, cId, cBP, cBI⟩ :=
    outer_pre_phase_c Q c0 Cb K Cp X3 hE n d k L W16 M hL1 rfl
      (gSigns k τ (momentOrder (diffSet k P).card (2 ^ k)) (diffSet k P) L) (Jw k ε)
      (fun v _ w _ => Jw_lt k ε v w) 5 22 (ub_ev 0) (xin P ε) 64 wB wLB bT RT b0 S Y0 s2 b1 b2
      ((Q2 0 (by decide)).trans p0') ((Q2 1 (by decide)).trans p1') ((Q2 2 (by decide)).trans p2')
      ((Q2 3 (by decide)).trans p3') ((Q2 4 (by decide)).trans p4') ((Q2 5 (by decide)).trans p5')
      ((Q2 8 (by decide)).trans p8') b9 ((Q2 15 (by decide)).trans p15') ((Q2 36 (by decide)).trans p36')
      ((Q2 40 (by decide)).trans p40') ((Q2 46 (by decide)).trans hbT) b51 b52 b57 b58 b60
      (fun i hi => by
        have : (64 : ℤ) + i < wLB := by
          have : (i : ℤ) < n := by exact_mod_cast hi
          rw [hwLB]; (first | omega | linarith)
        rw [BI _ (by (first | omega | linarith)) (by rintro ⟨h, -⟩; (first | omega | linarith))]; exact aRB i hi)
      hW2 (fun j hj => bLT j hj)
      (by rw [BI _ (by (first | omega | linarith)) (by rintro ⟨-, h⟩; (first | omega | linarith))]; exact w1)
      (by rw [BI _ (by (first | omega | linarith)) (by rintro ⟨-, h⟩; (first | omega | linarith)), w2]; push_cast; rfl)
      (fun i hi c hc => by
        have hz : 1 + (i : ℤ) * d + c < bT - RT := by
          have : i * d + c < n * d := by
            have := Nat.mul_le_mul_right d (show i + 1 ≤ n from hi); rw [add_mul, one_mul] at this; omega
          have : ((i * d + c : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at this hlow1; (first | omega | linarith)
        rw [BM _ (by (first | omega | linarith)), w5 _ (by rintro ⟨h, -⟩; (first | omega | linarith))]; rfl)
      (fun ℓ' r' => by
        have hy : bT + (-(2 ^ k : ℤ) - 1 - ((ℓ' : ℤ) * 2 ^ k + r')) < b0 := by
          have : (0 : ℤ) ≤ (ℓ' : ℤ) * 2 ^ k + r' := by positivity
          (first | omega | linarith)
        rw [BM _ hy]; exact w3 ℓ' r')
      hY02 (fun q _ => by rw [Q2 (200 + q) (by simp; omega), hP200]; simp; (first | omega | linarith))
      (fun z hz => by
        have hz' := abs_le.1 hz
        rw [BI _ (by (first | omega | linarith)) (by rintro ⟨-, h⟩; (first | omega | linarith))]; exact w4 z hz)
      hR hlow1 (by (first | omega | linarith)) (by push_cast at hnM ⊢; rw [hS]; (first | omega | linarith))
      (by have h := hlow2'; rw [edp] at h; push_cast at h ⊢; (first | omega | linarith))
      (by (first | omega | linarith)) (by (first | omega | linarith))
  set s3 := run Q s2 detTape u3 with hs3
  -- frames of C, read off
  have CM : ∀ z, bT + RT < z → ¬ SvAll b0 S M (2 ^ k) n z → s3.core.mem z = s2.core.mem z :=
    fun z hz h => cM z (by rintro ⟨-, h'⟩; (first | omega | linarith)) h
  have CM' : ∀ z, z < bT - RT → s3.core.mem z = s2.core.mem z := fun z hz => cM z (by rintro ⟨h', -⟩; (first | omega | linarith))
    (by rintro ⟨i', -, v', -, h1, -⟩
        have : (0 : ℤ) ≤ (v' : ℤ) * S := by positivity
        have : (0 : ℤ) ≤ (i' : ℤ) * M := by positivity
        (first | omega | linarith))
  have CI : ∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → s3.integerMemory z = s2.integerMemory z := cI
  have CP' : ∀ y, y < 200 → y ∉ CP → y ∉ BP → s3.core.ptrs y = s1.core.ptrs y :=
    fun y h1 h2 h3 => (cP y h1 h2).trans (Q2 y h3)
  have hu2' : u2 ≤ TB Cb K Cp n dp (16 ^ walkLen ε) (2 ^ m) δ := hu2
  have hu3' : u3 ≤ n * Bpt k (2 ^ m) (16 ^ walkLen ε) + 1 := hu3
  refine ⟨u1 + u2 + u3, t, m, wB, bT, RT, R3, rfl, rfl, by clear hu2 hu3; omega, htT, hq, hmin, ?_⟩
  rw [run_add, run_add, ← hs1, ← hs2, ← hs3]
  refine ⟨c1, c2, by rw [c3, b3, a3], by rw [CP' 0 (by norm_num) (by decide) (by decide), p0'],
    by rw [CP' 1 (by norm_num) (by decide) (by decide), p1'], by rw [CP' 2 (by norm_num) (by decide) (by decide), p2'],
    by rw [CP' 3 (by norm_num) (by decide) (by decide), p3'], by rw [CP' 4 (by norm_num) (by decide) (by decide), p4'],
    by rw [CP' 5 (by norm_num) (by decide) (by decide), p5'], by rw [CP' 7 (by norm_num) (by decide) (by decide), p7'],
    by rw [CP' 8 (by norm_num) (by decide) (by decide), p8'], by rw [CP' 15 (by norm_num) (by decide) (by decide), p15'],
    by rw [CP' 36 (by norm_num) (by decide) (by decide), p36'],
    by rw [CP' 40 (by norm_num) (by decide) (by decide), p40'],
    by rw [CP' 46 (by norm_num) (by decide) (by decide), hbT], by rw [cP 51 (by norm_num) (by decide), b51],
    by rw [cP 52 (by norm_num) (by decide), b52], by rw [cP 57 (by norm_num) (by decide), b57],
    by rw [cP 58 (by norm_num) (by decide), b58], ?_, cIL, by rw [cId]; push_cast; rfl, ?_, fun r h1 h2 => cZ r h1 h2 (by omega),
    cBI, hRbig, ?_, ?_, ?_, ?_, ?_, ?_, hnb, by (first | omega | linarith), hlow1, hRT0, hR31, hnM'⟩
  -- the inner windows
  · intro v hv
    have hv' : v < 2 ^ k := hv
    refine inner_window _ δ (2 ^ k) b0 R3 hnM' hR31 s3.core.mem s3.integerMemory v hv' ?_ ?_ ?_ ?_ ?_ ?_
    · have hz : bT + RT < b0 + (v : ℤ) * S := by
        have : (0 : ℤ) ≤ (v : ℤ) * S := by positivity
        (first | omega | linarith)
      rw [CM _ hz (fun h => by
        obtain ⟨i, -, c', -, e⟩ := svall_local b0 R3 M (2 ^ k) n hnM' v 0 (by rw [abs_zero]; (first | omega | linarith)) (by rw [add_zero]; exact h)
        have : (0 : ℤ) ≤ (i : ℤ) * M := by positivity
        omega)]
      exact (bH v hv).1
    · have hz : ¬ (bT - RT ≤ b0 + (v : ℤ) * S ∧ b0 + (v : ℤ) * S ≤ bT + RT) := by
        rintro ⟨-, h⟩; have : (0 : ℤ) ≤ (v : ℤ) * S := by positivity
        (first | omega | linarith)
      rw [CI _ hz]; exact (bH v hv).2.1
    · have hz : ¬ (bT - RT ≤ b0 + (v : ℤ) * S + 1 ∧ b0 + (v : ℤ) * S + 1 ≤ bT + RT) := by
        rintro ⟨-, h⟩; have : (0 : ℤ) ≤ (v : ℤ) * S := by positivity
        (first | omega | linarith)
      rw [CI _ hz, (bH v hv).2.2]
    · intro i c'
      have hcL : (c' : ℕ) / L < W16 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [← hM]; exact c'.isLt)
      have hcl : (c' : ℕ) % L < L := Nat.mod_lt _ (by omega)
      have := cD i i.isLt v hv' ((c' : ℕ) / L) hcL ((c' : ℕ) % L) hcl
      rw [Nat.div_add_mod' (c' : ℕ) L] at this
      rw [this, innerPts_apply]
    · intro z hz hz0 hS'
      have hz' := abs_le.1 hz
      have hzz : bT + RT < b0 + (v : ℤ) * S + z := by
        have : (0 : ℤ) ≤ (v : ℤ) * S := by positivity
        (first | omega | linarith)
      rw [CM _ hzz hS', bF.2.2.1 _ (by
        rintro ⟨v', -, e⟩
        exact hz0 (blk_eq b0 R3 hR31 v v' z 0 hz le_rfl (by norm_num) (by rw [e]; ring))),
        w5 _ (by rintro ⟨-, h⟩; (first | omega | linarith))]
      exact inp_mem_big _ _ _ (by push_cast at hlow1 ⊢; (first | omega | linarith))
    · intro z hz hz0 hz1
      have hz' := abs_le.1 hz
      have hzz : bT + RT < b0 + (v : ℤ) * S + z := by
        have : (0 : ℤ) ≤ (v : ℤ) * S := by positivity
        (first | omega | linarith)
      rw [CI _ (by rintro ⟨-, h⟩; (first | omega | linarith)), bF.2.2.2 _ (by
        rintro (⟨-, h⟩ | ⟨v', -, e | e⟩)
        · (first | omega | linarith)
        · exact hz0 (blk_eq b0 R3 hR31 v v' z 0 hz le_rfl (by norm_num) (by rw [e]; ring))
        · exact hz1 (blk_eq b0 R3 hR31 v v' z 1 hz (by norm_num) le_rfl (by rw [e]))),
        w6 _ (by rintro ⟨-, h⟩; (first | omega | linarith)) (by rintro ⟨-, h⟩; (first | omega | linarith))]
      exact inp_im_out _ _ _ (by (first | omega | linarith)) (by (first | omega | linarith))
  -- the signs
  · intro ℓ' r'
    have hsz := signs_in_RT L k (JA c0 n d ε) t n ((n : ℤ) + (dp : ℕ) + 3) hYt hL1 htT
    have hl : (ℓ' : ℤ) + 1 ≤ L := by exact_mod_cast ℓ'.isLt
    have hr : (r' : ℤ) + 1 ≤ 2 ^ k := by exact_mod_cast r'.isLt
    have hk0 : (0 : ℤ) ≤ 2 ^ k := by positivity
    have h1 : -RT ≤ -(2 ^ k : ℤ) - 1 - ((ℓ' : ℤ) * 2 ^ k + r') := by
      have : ((ℓ' : ℤ) + 1) * 2 ^ k ≤ (L : ℤ) * 2 ^ k := mul_le_mul_of_nonneg_right hl hk0
      have e : (((L + 1) * 2 ^ k : ℕ) : ℤ) ≤ RT := by rw [hRT]; unfold RTA; exact hsz
      push_cast at e; linarith only [this, hr, e]
    have h2 : -(2 ^ k : ℤ) - 1 - ((ℓ' : ℤ) * 2 ^ k + r') < -((2 ^ k : ℕ) : ℤ) := by
      have : (0 : ℤ) ≤ (ℓ' : ℤ) * 2 ^ k + r' := by positivity
      push_cast; (first | omega | linarith)
    rw [cS _ h1 h2, BM _ (by have : (0 : ℤ) ≤ (ℓ' : ℤ) * 2 ^ k + r' := by positivity
                             (first | omega | linarith))]
    exact w3 ℓ' r'
  -- rows
  · intro i hi
    have : (64 : ℤ) + i < wLB := by
      have : (i : ℤ) < n := by exact_mod_cast hi
      rw [hwLB]; (first | omega | linarith)
    rw [CI _ (by rintro ⟨h, -⟩; (first | omega | linarith)), BI _ (by (first | omega | linarith)) (by rintro ⟨h, -⟩; (first | omega | linarith))]; exact aRB i hi
  -- walk table
  · intro v w
    have hlt : (v : ℕ) * W16 + w < dp * W16 := by
      have := Nat.mul_le_mul_right W16 (show (v : ℕ) + 1 ≤ dp from v.isLt); rw [add_mul, one_mul] at this
      have hw : (w : ℕ) < W16 := w.isLt
      omega
    have hz : wB + (((v : ℕ) * W16 + w : ℕ) : ℤ) < wLB := by
      have : (((v : ℕ) * W16 + w : ℕ) : ℤ) < ((dp * W16 : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [hwLB]; (first | omega | linarith)
    rw [CI _ (by rintro ⟨h, -⟩; (first | omega | linarith)), BI _ (by (first | omega | linarith)) (by rintro ⟨h, -⟩; (first | omega | linarith))]
    exact walk_table k ε wB s1 aW v w
  -- wL table
  · intro j hj
    have hz : wLB + j < bT - RT := by
      have : (j : ℤ) < (dp : ℕ) := by exact_mod_cast hj
      (first | omega | linarith)
    rw [CI _ (by rintro ⟨h, -⟩; (first | omega | linarith))]; exact bLT j hj
  -- input
  · intro i c'
    have hz : 1 + (((i : ℕ) * d + c' : ℕ) : ℤ) < bT - RT := by
      have : (i : ℕ) * d + c' < n * d := by
        have := Nat.mul_le_mul_right d (show (i : ℕ) + 1 ≤ n from i.isLt); rw [add_mul, one_mul] at this
        have := c'.isLt; omega
      have : (((i : ℕ) * d + c' : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by exact_mod_cast this
      (first | omega | linarith)
    rw [CM' _ hz, BM _ (by (first | omega | linarith)), w5 _ (by rintro ⟨h, -⟩; (first | omega | linarith)),
      show (1 : ℤ) + (((i : ℕ) * d + c' : ℕ) : ℤ) = 1 + ((i : ℕ) : ℤ) * (d : ℤ) + ((c' : ℕ) : ℤ) by push_cast; ring,
      inp_pts]
  -- integer cells 0 and 1
  · have h0 : (0 : ℤ) < bT - RT := by (first | omega | linarith)
    rw [CI _ (by rintro ⟨h, -⟩; (first | omega | linarith)), BI _ (by (first | omega | linarith)) (by rintro ⟨h, -⟩; rw [hwLB] at h; (first | omega | linarith)),
      w6 _ (by rintro ⟨h, -⟩; (first | omega | linarith)) (by rintro ⟨h, -⟩; (first | omega | linarith)), inp_im0]
  · have h0 : (1 : ℤ) < bT - RT := by
      have : (0 : ℤ) ≤ ((n * d : ℕ) : ℤ) := by positivity
      have : (1 : ℤ) ≤ ((n * d : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
      (first | omega | linarith)
    rw [CI _ (by rintro ⟨h, -⟩; (first | omega | linarith)), BI _ (by (first | omega | linarith)) (by rintro ⟨h, -⟩; rw [hwLB] at h; (first | omega | linarith)),
      w6 _ (by rintro ⟨h, -⟩; (first | omega | linarith)) (by rintro ⟨h, -⟩; (first | omega | linarith)), inp_im1]

end DetANN.Thm11

theorem solution : type_of% @DetANN.Thm11.outer_pre_stage_abc := @DetANN.Thm11.outer_pre_stage_abc
