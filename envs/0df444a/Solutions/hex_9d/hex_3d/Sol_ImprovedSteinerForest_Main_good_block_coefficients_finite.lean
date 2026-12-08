-- Prove2me | solution 1 for ImprovedSteinerForest.Main.good_block_coefficients_finite
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T18:04:57.673036+00:00
-- url     : https://prove2.me/submissions/21f4cce0-05f0-403b-b1c3-ed42e592ab8f

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option Elab.async false


namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def rowWeight (i : MenuRow) : ℚ := (i.num : ℚ) / 10 ^ 14

def pos (x : ℚ) : ℚ := max x 0

def maxIcc (lo hi : ℕ) (f : ℕ → ℚ) : ℚ :=
  if h : (Finset.Icc lo hi).Nonempty then (Finset.Icc lo hi).sup' h f else 0

def g : ℚ := 1943 / 1000

def ε : ℚ := 6005367 / 10 ^ 8

def η : ℚ := 1 / 10 ^ 6

def b : ℚ := 2611195029 / 10 ^ 10

def aLo : ℚ := 2798113337 / 10 ^ 10

def aHi : ℚ := 2798113338 / 10 ^ 10

def omegaLo (n : ℕ) : ℚ :=
  (aLo - b) * pos (4 - n) + (aLo - b - b ^ 2 / 4) * (pos (8 - n) - 3 * pos (4 - n))

def ellF (v n k : ℕ) : ℚ :=
  maxIcc 1 (min v (n - 1)) (fun r => min (n : ℚ) (2 * r) - g * pos (2 * r + 2 - n - k))

def lam (n j : ℕ) : ℚ :=
  let d : ℤ := (n : ℤ) - 2 * j
  if d = 0 then 2 - 2 * g
  else if d % 2 = 0 then min (n : ℚ) (2 * d) else min (n : ℚ) (2 * d + 1 - g)

def ellS (v d0 n k : ℕ) : ℚ :=
  maxIcc 1 (min v (n - 1)) (fun r => min (n : ℚ) (2 * r) - g * pos (4 * r - 4 * d0 - n - k))

def zetaM (u v n j : ℕ) : ℚ :=
  if j ≤ u ∧ n - j ≤ v then g - 1
  else if j ≤ u then g * pos (2 * v + 2 - n) / n - min 1 (2 * v / (n : ℚ))
  else - ellF v n 0 / n

def zeta : Rule → ℕ → ℕ → ℕ → ℕ → ℚ
  | .M, u, v, n, j => zetaM u v n j
  | .H, u, v, n, j =>
    if j ≤ u then zetaM u v n j
    else if n - j ≤ v then - max 0 (lam n j) / n
    else - min 1 (2 * v / (n : ℚ))
  | .S d0, u, v, n, j =>
    if j ≤ u ∧ n - j ≤ v then g - 1
    else if n - j ≤ v ∧ (n : ℤ) - 2 * j ≤ d0 then - max 0 (lam n j) / n
    else - (1 / (n : ℚ)) *
      (if n - j ≤ v then max (max (ellF v n 0) (ellS v d0 n 0)) (lam n j)
       else max (ellF v n 0) (ellS v d0 n 0))

def wb : ℚ := 97657180068683 / 10 ^ 14

def ws : ℚ := 10000 / 10 ^ 14

def wr : ℚ := 66198579034854 / 10 ^ 14

def wp : ℚ := 5207525337555 / 10 ^ 14

def cG (n j : ℕ) : ℚ :=
  ws - 2 * ε * wb + (-aHi - η + b * (2 - 2 / (n : ℚ)) + omegaLo n / n) * wr
    + ((if n = 2 then g else 0) + (if n = 3 then g / 3 else 0) - 2 / (n : ℚ)) * wp
    + (menuRows.map (fun i => rowWeight i / (i.u : ℚ) * zeta i.rule i.u i.v n j)).sum

end P2MSteinerCertificate


namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main

@[simp] theorem pos_cast (q : ℚ) : (pos q : ℝ) = Certificate.pos (q : ℝ) := by
  simp [pos, Certificate.pos]

theorem maxIcc_cast (lo hi : ℕ) (f : ℕ → ℚ) :
    (maxIcc lo hi f : ℝ) = Certificate.maxIcc lo hi (fun n => (f n : ℝ)) := by
  unfold maxIcc Certificate.maxIcc
  split_ifs with h
  · exact Finset.apply_sup'_eq_sup'_comp h (fun q : ℚ => (q : ℝ))
      (by intro x y; exact Rat.cast_max x y)
  · simp

@[simp] theorem g_cast : (g : ℝ) = Certificate.g := by norm_num [g, Certificate.g]
@[simp] theorem ε_cast : (ε : ℝ) = Certificate.ε := by norm_num [ε, Certificate.ε]
@[simp] theorem η_cast : (η : ℝ) = Certificate.η := by norm_num [η, Certificate.η]
@[simp] theorem b_cast : (b : ℝ) = Certificate.b := by norm_num [b, Certificate.b]
@[simp] theorem aLo_cast : (aLo : ℝ) = Certificate.aLo := by norm_num [aLo, Certificate.aLo]
@[simp] theorem aHi_cast : (aHi : ℝ) = Certificate.aHi := by norm_num [aHi, Certificate.aHi]
@[simp] theorem wb_cast : (wb : ℝ) = Certificate.wb := by norm_num [wb, Certificate.wb]
@[simp] theorem ws_cast : (ws : ℝ) = Certificate.ws := by norm_num [ws, Certificate.ws]
@[simp] theorem wr_cast : (wr : ℝ) = Certificate.wr := by norm_num [wr, Certificate.wr]
@[simp] theorem wp_cast : (wp : ℝ) = Certificate.wp := by norm_num [wp, Certificate.wp]

@[simp] theorem rowWeight_cast (i : Certificate.MenuRow) :
    (rowWeight i : ℝ) = i.w := by
  simp [rowWeight, Certificate.MenuRow.w]

@[simp] theorem omegaLo_cast (n : ℕ) : (omegaLo n : ℝ) = Certificate.omegaLo n := by
  simp [omegaLo, Certificate.omegaLo]

@[simp] theorem ellF_cast (v n k : ℕ) : (ellF v n k : ℝ) = Certificate.ellF v n k := by
  simp [ellF, Certificate.ellF, maxIcc_cast]

@[simp] theorem lam_cast (n j : ℕ) : (lam n j : ℝ) = Certificate.lam n j := by
  unfold lam Certificate.lam
  dsimp only
  split_ifs <;> simp

@[simp] theorem ellS_cast (v d0 n k : ℕ) :
    (ellS v d0 n k : ℝ) = Certificate.ellS v d0 n k := by
  simp [ellS, Certificate.ellS, maxIcc_cast]

@[simp] theorem zetaM_cast (u v n j : ℕ) :
    (zetaM u v n j : ℝ) = Certificate.zetaM u v n j := by
  unfold zetaM Certificate.zetaM
  split_ifs <;> simp

@[simp] theorem zeta_cast (D : Certificate.Rule) (u v n j : ℕ) :
    (zeta D u v n j : ℝ) = Certificate.zeta D u v n j := by
  cases D <;> simp only [zeta, Certificate.zeta]
  all_goals try split_ifs
  all_goals simp

theorem list_sum_cast (l : List ℚ) :
    ((l.sum : ℚ) : ℝ) = (l.map (fun q : ℚ => (q : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons q qs ih => simp [ih]

@[simp] theorem cG_cast (n j : ℕ) : (cG n j : ℝ) = Certificate.cG n j := by
  unfold cG Certificate.cG
  by_cases h2 : n = 2 <;> by_cases h3 : n = 3 <;>
    simp only [h2, h3, if_true, if_false, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_zero,
      g_cast, ε_cast, η_cast, b_cast, aHi_cast, ws_cast, wb_cast, wr_cast, wp_cast,
      omegaLo_cast, zeta_cast, rowWeight_cast, list_sum_cast, List.map_map, Function.comp_def]
  all_goals norm_num

end P2MSteinerCertificate


set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace P2MSteinerCertificate

def toQ (z : ℤ) : ℚ := z / 1000

@[simp] theorem toQ_add (a b : ℤ) : toQ (a + b) = toQ a + toQ b := by
  simp [toQ, add_div]

@[simp] theorem toQ_sub (a b : ℤ) : toQ (a - b) = toQ a - toQ b := by
  simp [toQ, sub_div]

@[simp] theorem toQ_zero : toQ 0 = 0 := by norm_num [toQ]

@[simp] theorem toQ_max (a b : ℤ) : toQ (max a b) = max (toQ a) (toQ b) := by
  simp only [toQ, Int.cast_max]
  exact (max_div_div_right (by norm_num : (0 : ℚ) ≤ 1000) _ _).symm

@[simp] theorem toQ_min (a b : ℤ) : toQ (min a b) = min (toQ a) (toQ b) := by
  simp only [toQ, Int.cast_min]
  exact (min_div_div_right (by norm_num : (0 : ℚ) ≤ 1000) _ _).symm

def maxIccI (lo hi : ℕ) (f : ℕ → ℤ) : ℤ :=
  if h : (Finset.Icc lo hi).Nonempty then (Finset.Icc lo hi).sup' h f else 0

theorem maxIccI_correct (lo hi : ℕ) (f : ℕ → ℤ) :
    toQ (maxIccI lo hi f) = maxIcc lo hi (fun n => toQ (f n)) := by
  unfold maxIccI maxIcc
  split_ifs with h
  · exact Finset.apply_sup'_eq_sup'_comp h toQ toQ_max
  · exact toQ_zero

def ellFI (v n k : ℕ) : ℤ :=
  maxIccI 1 (min v (n - 1)) (fun r =>
    1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0)

def lamI (n j : ℕ) : ℤ :=
  let d : ℤ := (n : ℤ) - 2 * j
  if d = 0 then 2000 - 2 * 1943
  else if d % 2 = 0 then 1000 * min (n : ℤ) (2 * d)
  else min (1000 * (n : ℤ)) (2000 * d + 1000 - 1943)

def ellSI (v d0 n k : ℕ) : ℤ :=
  maxIccI 1 (min v (n - 1)) (fun r =>
    1000 * min (n : ℤ) (2 * r) - 1943 * max (4 * r - 4 * (d0 : ℤ) - n - k) 0)

@[simp] theorem ellFI_correct (v n k : ℕ) : toQ (ellFI v n k) = ellF v n k := by
  unfold ellFI ellF
  rw [maxIccI_correct]
  congr 1
  funext r
  simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
    Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
  ring

@[simp] theorem lamI_correct (n j : ℕ) : toQ (lamI n j) = lam n j := by
  unfold lamI lam
  dsimp only
  split_ifs
  all_goals try rw [toQ_min]
  all_goals
    simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
      Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
  · norm_num
  · ring
  · congr 1 <;> ring

@[simp] theorem ellSI_correct (v d0 n k : ℕ) : toQ (ellSI v d0 n k) = ellS v d0 n k := by
  unfold ellSI ellS
  rw [maxIccI_correct]
  congr 1
  funext r
  simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_min, Int.cast_natCast,
    Int.cast_max, Int.cast_add, Int.cast_zero, pos, g]
  ring

end P2MSteinerCertificate


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace P2MSteinerCertificate

def ellFArg (v n k : ℕ) : ℕ := min v (max 1 ((n + k - 1) / 2))

def ellFIFast (v n k : ℕ) : ℤ :=
  if k > 1 then ellFI v n k
  else if v = 0 ∨ n ≤ 1 then 0
  else let r := ellFArg v n k
    1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0

theorem ellFArg_mem (v n k : ℕ) (hv : 0 < v) (hn : 2 ≤ n) (hk : k ≤ 1) :
    ellFArg v n k ∈ Finset.Icc 1 (min v (n - 1)) := by
  simp only [Finset.mem_Icc, ellFArg]
  omega

theorem ellFArg_max (v n k r : ℕ) (hv : 0 < v) (hn : 2 ≤ n) (hk : k ≤ 1)
    (hr : r ∈ Finset.Icc 1 (min v (n - 1))) :
    1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0 ≤
      1000 * min (n : ℤ) (2 * ellFArg v n k) -
        1943 * max (2 * ellFArg v n k + 2 - (n : ℤ) - k) 0 := by
  simp only [Finset.mem_Icc] at hr
  dsimp only [ellFArg]
  omega

@[simp] theorem ellFIFast_correct (v n k : ℕ) : ellFIFast v n k = ellFI v n k := by
  unfold ellFIFast
  split_ifs with hk he
  · rfl
  · unfold ellFI maxIccI
    have h : ¬(Finset.Icc 1 (min v (n - 1))).Nonempty := by
      simp only [Finset.nonempty_Icc]
      omega
    simp [h]
  · have hv : 0 < v := by omega
    have hn : 2 ≤ n := by omega
    have hk' : k ≤ 1 := by omega
    have hmem := ellFArg_mem v n k hv hn hk'
    unfold ellFI maxIccI
    rw [dif_pos ⟨ellFArg v n k, hmem⟩]
    apply le_antisymm
    · exact Finset.le_sup' (fun r : ℕ =>
        1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0) hmem
    · exact Finset.sup'_le ⟨ellFArg v n k, hmem⟩ (fun r : ℕ =>
        1000 * min (n : ℤ) (2 * r) - 1943 * max (2 * r + 2 - (n : ℤ) - k) 0)
        (fun r hr => ellFArg_max v n k r hv hn hk' hr)

def ellSArgLo (v d0 n k : ℕ) : ℕ :=
  min (min v (n - 1)) (max 1 ((4 * d0 + n + k) / 4))

def ellSArgHi (v d0 n k : ℕ) : ℕ :=
  min (min v (n - 1)) (max 1 ((4 * d0 + n + k + 3) / 4))

def ellSITerm (d0 n k r : ℕ) : ℤ :=
  1000 * min (n : ℤ) (2 * r) - 1943 * max (4 * r - 4 * (d0 : ℤ) - n - k) 0

def ellSIFast (v d0 n k : ℕ) : ℤ :=
  if v = 0 ∨ n ≤ 1 then 0
  else max (ellSITerm d0 n k (ellSArgLo v d0 n k)) (ellSITerm d0 n k (ellSArgHi v d0 n k))

theorem ellSArgLo_mem (v d0 n k : ℕ) (hv : 0 < v) (hn : 2 ≤ n) :
    ellSArgLo v d0 n k ∈ Finset.Icc 1 (min v (n - 1)) := by
  simp only [Finset.mem_Icc, ellSArgLo]
  omega

theorem ellSArgHi_mem (v d0 n k : ℕ) (hv : 0 < v) (hn : 2 ≤ n) :
    ellSArgHi v d0 n k ∈ Finset.Icc 1 (min v (n - 1)) := by
  simp only [Finset.mem_Icc, ellSArgHi]
  omega

theorem ellSArg_max (v d0 n k r : ℕ) (hv : 0 < v) (hn : 2 ≤ n)
    (hr : r ∈ Finset.Icc 1 (min v (n - 1))) :
    ellSITerm d0 n k r ≤
      max (ellSITerm d0 n k (ellSArgLo v d0 n k)) (ellSITerm d0 n k (ellSArgHi v d0 n k)) := by
  simp only [Finset.mem_Icc] at hr
  by_cases h : r ≤ (4 * d0 + n + k) / 4
  · apply le_trans _ (le_max_left _ _)
    dsimp only [ellSITerm, ellSArgLo]
    omega
  · apply le_trans _ (le_max_right _ _)
    dsimp only [ellSITerm, ellSArgHi]
    omega

@[simp] theorem ellSIFast_correct (v d0 n k : ℕ) : ellSIFast v d0 n k = ellSI v d0 n k := by
  unfold ellSIFast
  split_ifs with he
  · unfold ellSI maxIccI
    have h : ¬(Finset.Icc 1 (min v (n - 1))).Nonempty := by
      simp only [Finset.nonempty_Icc]
      omega
    simp [h]
  · have hv : 0 < v := by omega
    have hn : 2 ≤ n := by omega
    have hlo := ellSArgLo_mem v d0 n k hv hn
    have hhi := ellSArgHi_mem v d0 n k hv hn
    unfold ellSI maxIccI
    rw [dif_pos ⟨ellSArgLo v d0 n k, hlo⟩]
    apply le_antisymm
    · exact max_le (Finset.le_sup' (ellSITerm d0 n k) hlo)
        (Finset.le_sup' (ellSITerm d0 n k) hhi)
    · exact Finset.sup'_le ⟨ellSArgLo v d0 n k, hlo⟩ (ellSITerm d0 n k)
        (fun r hr => ellSArg_max v d0 n k r hv hn hr)

end P2MSteinerCertificate


set_option autoImplicit false
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

@[simp] theorem toQ_neg (a : ℤ) : toQ (-a) = -toQ a := by simp [toQ]; ring

def zetaMI (u v n j : ℕ) : ℤ :=
  if j ≤ u ∧ n - j ≤ v then 943 * (n : ℤ)
  else if j ≤ u then
    1943 * max (2 * (v : ℤ) + 2 - n) 0 - 1000 * min (n : ℤ) (2 * v)
  else -ellFI v n 0

def zetaI : Rule → ℕ → ℕ → ℕ → ℕ → ℤ
  | .M, u, v, n, j => zetaMI u v n j
  | .H, u, v, n, j =>
    if j ≤ u then zetaMI u v n j
    else if n - j ≤ v then -max 0 (lamI n j)
    else -1000 * min (n : ℤ) (2 * v)
  | .S d0, u, v, n, j =>
    if j ≤ u ∧ n - j ≤ v then 943 * (n : ℤ)
    else if n - j ≤ v ∧ (n : ℤ) - 2 * j ≤ d0 then -max 0 (lamI n j)
    else -(if n - j ≤ v then max (max (ellFI v n 0) (ellSI v d0 n 0)) (lamI n j)
           else max (ellFI v n 0) (ellSI v d0 n 0))

theorem min_one_div_nat (v n : ℕ) (hn : 0 < n) :
    min (1 : ℚ) (2 * v / (n : ℚ)) = min (n : ℚ) (2 * v) / n := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  simpa only [div_self (ne_of_gt hnQ)] using
    (min_div_div_right (le_of_lt hnQ) (n : ℚ) (2 * v))

theorem base_score_scaled (n : ℕ) (hn : 0 < n) :
    toQ (943 * (n : ℤ)) / n = g - 1 := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [toQ, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, g]
  field_simp
  ring

@[simp] theorem zetaMI_correct (u v n j : ℕ) (hn : 0 < n) :
    toQ (zetaMI u v n j) / n = zetaM u v n j := by
  unfold zetaMI zetaM
  split_ifs
  · exact base_score_scaled n hn
  · rw [min_one_div_nat v n hn]
    simp only [toQ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_max, Int.cast_min, Int.cast_add, Int.cast_zero, g, pos]
    ring
  · simp

@[simp] theorem zetaI_correct (D : Rule) (u v n j : ℕ) (hn : 0 < n) :
    toQ (zetaI D u v n j) / n = zeta D u v n j := by
  cases D with
  | M => exact zetaMI_correct u v n j hn
  | H =>
    simp only [zetaI, zeta]
    split_ifs
    · exact zetaMI_correct u v n j hn
    · simp
    · rw [min_one_div_nat v n hn]
      simp only [toQ, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_min, Int.cast_natCast]
      ring
  | S d0 =>
    simp only [zetaI, zeta]
    split_ifs
    · exact base_score_scaled n hn
    · simp
    · simp only [toQ_neg, toQ_max, ellFI_correct, ellSI_correct, lamI_correct]
      ring
    · simp only [toQ_neg, toQ_max, ellFI_correct, ellSI_correct]
      ring

end P2MSteinerCertificate


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace P2MSteinerCertificate
open ImprovedSteinerForest.Main.Certificate (Rule MenuRow menuRows)

def zetaMIFast (u v n j : ℕ) : ℤ :=
  if j ≤ u ∧ n - j ≤ v then 943 * (n : ℤ)
  else if j ≤ u then
    1943 * max (2 * (v : ℤ) + 2 - n) 0 - 1000 * min (n : ℤ) (2 * v)
  else -ellFIFast v n 0

def zetaIFast : Rule → ℕ → ℕ → ℕ → ℕ → ℤ
  | .M, u, v, n, j => zetaMIFast u v n j
  | .H, u, v, n, j =>
    if j ≤ u then zetaMIFast u v n j
    else if n - j ≤ v then -max 0 (lamI n j)
    else -1000 * min (n : ℤ) (2 * v)
  | .S d0, u, v, n, j =>
    if j ≤ u ∧ n - j ≤ v then 943 * (n : ℤ)
    else if n - j ≤ v ∧ (n : ℤ) - 2 * j ≤ d0 then -max 0 (lamI n j)
    else -(if n - j ≤ v then max (max (ellFIFast v n 0) (ellSIFast v d0 n 0)) (lamI n j)
           else max (ellFIFast v n 0) (ellSIFast v d0 n 0))

@[simp] theorem zetaMIFast_correct (u v n j : ℕ) : zetaMIFast u v n j = zetaMI u v n j := by
  simp only [zetaMIFast, zetaMI, ellFIFast_correct]

@[simp] theorem zetaIFast_correct (D : Rule) (u v n j : ℕ) :
    zetaIFast D u v n j = zetaI D u v n j := by
  cases D <;> simp only [zetaIFast, zetaI, zetaMIFast_correct, ellFIFast_correct, ellSIFast_correct]

def omegaNum (n : ℕ) : ℤ :=
  4 * 10 ^ 10 * (2798113337 - 2611195029) * max (4 - (n : ℤ)) 0 +
    (4 * 10 ^ 10 * (2798113337 - 2611195029) - 2611195029 ^ 2) *
      (max (8 - (n : ℤ)) 0 - 3 * max (4 - (n : ℤ)) 0)

def linearNum (n : ℕ) : ℤ := 2424266720 * (n : ℤ) - 5222390058

def pairNum (n : ℕ) : ℤ :=
  (if n = 2 then 3886 else 0) + (if n = 3 then 1943 else 0) - 2000

def menuNum (i : MenuRow) (n j : ℕ) : ℤ :=
  (i.num : ℤ) * ((360360 / i.u : ℕ) : ℤ) * zetaIFast i.rule i.u i.v n j

def goodNum (n j : ℕ) : ℤ :=
  4 * 10 ^ 12 * 360360 * (n : ℤ) * (10000 * 10 ^ 8 - 2 * 6005367 * 97657180068683) +
    360360 * 66198579034854 * (4 * 10 ^ 10 * linearNum n + omegaNum n) +
    4 * 10 ^ 17 * 360360 * 5207525337555 * pairNum n +
    4 * 10 ^ 17 * (menuRows.map (fun i => menuNum i n j)).sum

def goodDen (n : ℕ) : ℚ := 4 * 10 ^ 34 * 360360 * (n : ℚ)

theorem omegaNum_correct (n : ℕ) :
    (omegaNum n : ℚ) / (4 * 10 ^ 20) = omegaLo n := by
  simp only [omegaNum, omegaLo, aLo, b, pos, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_max, Int.cast_zero]
  ring

theorem linearNum_correct (n : ℕ) (hn : 0 < n) :
    (linearNum n : ℚ) / (10 ^ 10 * (n : ℚ)) = -aHi - η + b * (2 - 2 / (n : ℚ)) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [linearNum, aHi, η, b, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  field_simp
  ring

theorem pairNum_correct (n : ℕ) (hn : 0 < n) :
    (pairNum n : ℚ) / (1000 * (n : ℚ)) =
      (if n = 2 then g else 0) + (if n = 3 then g / 3 else 0) - 2 / (n : ℚ) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  by_cases h2 : n = 2
  · subst n
    norm_num [pairNum, g]
  · by_cases h3 : n = 3
    · subst n
      norm_num [pairNum, g]
    · simp only [pairNum, h2, h3, if_false, zero_add, zero_sub, Int.cast_neg, Int.cast_ofNat]
      ring

theorem menu_u_valid (i : MenuRow) (hi : i ∈ menuRows) : 0 < i.u ∧ i.u ∣ 360360 := by
  have h : menuRows.all (fun i => decide (0 < i.u ∧ i.u ∣ 360360)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem menuNum_correct (i : MenuRow) (hi : i ∈ menuRows) (n j : ℕ) (hn : 0 < n) :
    (menuNum i n j : ℚ) =
      (10 ^ 17 * 360360 * (n : ℚ)) * (rowWeight i / (i.u : ℚ) * zeta i.rule i.u i.v n j) := by
  have hu := menu_u_valid i hi
  have huQ : (i.u : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hu.1)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [← zetaI_correct i.rule i.u i.v n j hn]
  simp only [menuNum, zetaIFast_correct, Int.cast_mul, Int.cast_natCast,
    Nat.cast_div hu.2 huQ, Nat.cast_ofNat, rowWeight, toQ]
  field_simp
  ring

theorem menuSumNum_correct (n j : ℕ) (hn : 0 < n) :
    ((menuRows.map (fun i => menuNum i n j)).sum : ℚ) =
      (10 ^ 17 * 360360 * (n : ℚ)) *
        (menuRows.map (fun i => rowWeight i / (i.u : ℚ) * zeta i.rule i.u i.v n j)).sum := by
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def]
  have hm : menuRows.map (fun i => (menuNum i n j : ℚ)) =
      menuRows.map (fun i => (10 ^ 17 * 360360 * (n : ℚ)) *
        (rowWeight i / (i.u : ℚ) * zeta i.rule i.u i.v n j)) := by
    apply List.map_congr_left
    intro i hi
    exact menuNum_correct i hi n j hn
  rw [hm, List.sum_map_mul_left]

theorem goodNum_correct (n j : ℕ) (hn : 0 < n) :
    (goodNum n j : ℚ) / goodDen n = cG n j := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [goodNum, goodDen, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  rw [menuSumNum_correct n j hn]
  unfold cG
  rw [← omegaNum_correct n, ← linearNum_correct n hn, ← pairNum_correct n hn]
  simp only [ws, ε, wb, wr, wp]
  field_simp
  ring

theorem goodDen_pos (n : ℕ) (hn : 0 < n) : 0 < goodDen n := by
  unfold goodDen
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  exact mul_pos (by norm_num) hnQ

end P2MSteinerCertificate

set_option Elab.async false
namespace P2MSteinerCertificate
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def rowCheckNum (n : ℕ) : Bool := (List.range (n / 2)).all (fun k => decide (0 ≤ goodNum n (k + 1)))
theorem num_row_2 : rowCheckNum 2 = true := by decide +kernel
theorem num_row_3 : rowCheckNum 3 = true := by decide +kernel
theorem num_row_4 : rowCheckNum 4 = true := by decide +kernel
theorem num_row_5 : rowCheckNum 5 = true := by decide +kernel
theorem num_row_6 : rowCheckNum 6 = true := by decide +kernel
theorem num_row_7 : rowCheckNum 7 = true := by decide +kernel
theorem num_row_8 : rowCheckNum 8 = true := by decide +kernel
theorem num_row_9 : rowCheckNum 9 = true := by decide +kernel
theorem num_row_10 : rowCheckNum 10 = true := by decide +kernel
theorem num_row_11 : rowCheckNum 11 = true := by decide +kernel
theorem num_row_12 : rowCheckNum 12 = true := by decide +kernel
theorem num_row_13 : rowCheckNum 13 = true := by decide +kernel
theorem num_row_14 : rowCheckNum 14 = true := by decide +kernel
theorem num_row_15 : rowCheckNum 15 = true := by decide +kernel
theorem num_row_16 : rowCheckNum 16 = true := by decide +kernel
theorem num_row_17 : rowCheckNum 17 = true := by decide +kernel
theorem num_row_18 : rowCheckNum 18 = true := by decide +kernel
theorem num_row_19 : rowCheckNum 19 = true := by decide +kernel
theorem num_row_20 : rowCheckNum 20 = true := by decide +kernel
theorem num_row_21 : rowCheckNum 21 = true := by decide +kernel
theorem num_row_22 : rowCheckNum 22 = true := by decide +kernel
theorem num_row_23 : rowCheckNum 23 = true := by decide +kernel
theorem num_row_24 : rowCheckNum 24 = true := by decide +kernel
theorem num_row_25 : rowCheckNum 25 = true := by decide +kernel
theorem num_row_26 : rowCheckNum 26 = true := by decide +kernel
theorem num_row_27 : rowCheckNum 27 = true := by decide +kernel
theorem num_row_28 : rowCheckNum 28 = true := by decide +kernel
theorem num_row_29 : rowCheckNum 29 = true := by decide +kernel
theorem num_row_30 : rowCheckNum 30 = true := by decide +kernel
theorem num_row_31 : rowCheckNum 31 = true := by decide +kernel
theorem num_row_32 : rowCheckNum 32 = true := by decide +kernel
theorem num_row_33 : rowCheckNum 33 = true := by decide +kernel
theorem num_row_34 : rowCheckNum 34 = true := by decide +kernel
theorem num_row_35 : rowCheckNum 35 = true := by decide +kernel
theorem num_row_36 : rowCheckNum 36 = true := by decide +kernel
theorem num_row_37 : rowCheckNum 37 = true := by decide +kernel
theorem num_row_38 : rowCheckNum 38 = true := by decide +kernel
theorem num_row_39 : rowCheckNum 39 = true := by decide +kernel
theorem num_row_40 : rowCheckNum 40 = true := by decide +kernel
theorem num_row_41 : rowCheckNum 41 = true := by decide +kernel
theorem num_row_42 : rowCheckNum 42 = true := by decide +kernel
theorem num_row_43 : rowCheckNum 43 = true := by decide +kernel
theorem num_row_44 : rowCheckNum 44 = true := by decide +kernel
theorem num_row_45 : rowCheckNum 45 = true := by decide +kernel
theorem num_row_46 : rowCheckNum 46 = true := by decide +kernel
theorem num_row_47 : rowCheckNum 47 = true := by decide +kernel
theorem num_row_48 : rowCheckNum 48 = true := by decide +kernel
theorem num_row_49 : rowCheckNum 49 = true := by decide +kernel
theorem num_row_50 : rowCheckNum 50 = true := by decide +kernel
theorem num_row_51 : rowCheckNum 51 = true := by decide +kernel
theorem num_row_52 : rowCheckNum 52 = true := by decide +kernel
theorem num_row_53 : rowCheckNum 53 = true := by decide +kernel
theorem num_row_54 : rowCheckNum 54 = true := by decide +kernel
theorem num_row_55 : rowCheckNum 55 = true := by decide +kernel
theorem num_row_56 : rowCheckNum 56 = true := by decide +kernel
theorem num_row_57 : rowCheckNum 57 = true := by decide +kernel
theorem num_row_58 : rowCheckNum 58 = true := by decide +kernel
theorem num_row_59 : rowCheckNum 59 = true := by decide +kernel
theorem num_row_60 : rowCheckNum 60 = true := by decide +kernel
theorem num_row_61 : rowCheckNum 61 = true := by decide +kernel
theorem num_row_62 : rowCheckNum 62 = true := by decide +kernel
theorem num_row_63 : rowCheckNum 63 = true := by decide +kernel
theorem num_row_64 : rowCheckNum 64 = true := by decide +kernel
theorem num_row_65 : rowCheckNum 65 = true := by decide +kernel
theorem num_row_66 : rowCheckNum 66 = true := by decide +kernel
theorem num_row_67 : rowCheckNum 67 = true := by decide +kernel
theorem num_row_68 : rowCheckNum 68 = true := by decide +kernel
theorem num_row_69 : rowCheckNum 69 = true := by decide +kernel
theorem num_row_70 : rowCheckNum 70 = true := by decide +kernel
theorem num_row_71 : rowCheckNum 71 = true := by decide +kernel
theorem num_row_72 : rowCheckNum 72 = true := by decide +kernel
theorem num_row_73 : rowCheckNum 73 = true := by decide +kernel
theorem num_row_74 : rowCheckNum 74 = true := by decide +kernel
theorem num_row_75 : rowCheckNum 75 = true := by decide +kernel
theorem num_row_76 : rowCheckNum 76 = true := by decide +kernel
theorem num_row_77 : rowCheckNum 77 = true := by decide +kernel
theorem num_row_78 : rowCheckNum 78 = true := by decide +kernel
theorem num_row_79 : rowCheckNum 79 = true := by decide +kernel
theorem num_row_80 : rowCheckNum 80 = true := by decide +kernel
theorem num_row_81 : rowCheckNum 81 = true := by decide +kernel
theorem num_row_82 : rowCheckNum 82 = true := by decide +kernel
end P2MSteinerCertificate


set_option autoImplicit false
namespace P2MSteinerCertificate

private theorem finite_checked (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 82) : rowCheckNum n = true := by
  interval_cases n
  · exact num_row_2
  · exact num_row_3
  · exact num_row_4
  · exact num_row_5
  · exact num_row_6
  · exact num_row_7
  · exact num_row_8
  · exact num_row_9
  · exact num_row_10
  · exact num_row_11
  · exact num_row_12
  · exact num_row_13
  · exact num_row_14
  · exact num_row_15
  · exact num_row_16
  · exact num_row_17
  · exact num_row_18
  · exact num_row_19
  · exact num_row_20
  · exact num_row_21
  · exact num_row_22
  · exact num_row_23
  · exact num_row_24
  · exact num_row_25
  · exact num_row_26
  · exact num_row_27
  · exact num_row_28
  · exact num_row_29
  · exact num_row_30
  · exact num_row_31
  · exact num_row_32
  · exact num_row_33
  · exact num_row_34
  · exact num_row_35
  · exact num_row_36
  · exact num_row_37
  · exact num_row_38
  · exact num_row_39
  · exact num_row_40
  · exact num_row_41
  · exact num_row_42
  · exact num_row_43
  · exact num_row_44
  · exact num_row_45
  · exact num_row_46
  · exact num_row_47
  · exact num_row_48
  · exact num_row_49
  · exact num_row_50
  · exact num_row_51
  · exact num_row_52
  · exact num_row_53
  · exact num_row_54
  · exact num_row_55
  · exact num_row_56
  · exact num_row_57
  · exact num_row_58
  · exact num_row_59
  · exact num_row_60
  · exact num_row_61
  · exact num_row_62
  · exact num_row_63
  · exact num_row_64
  · exact num_row_65
  · exact num_row_66
  · exact num_row_67
  · exact num_row_68
  · exact num_row_69
  · exact num_row_70
  · exact num_row_71
  · exact num_row_72
  · exact num_row_73
  · exact num_row_74
  · exact num_row_75
  · exact num_row_76
  · exact num_row_77
  · exact num_row_78
  · exact num_row_79
  · exact num_row_80
  · exact num_row_81
  · exact num_row_82

private theorem num_row_sound (n j : ℕ) (hc : rowCheckNum n = true)
    (hj : 1 ≤ j) (hjn : 2 * j ≤ n) : 0 ≤ goodNum n j := by
  have hmem : j - 1 ∈ List.range (n / 2) := by
    simp only [List.mem_range]
    omega
  have h := List.all_eq_true.mp hc (j - 1) hmem
  have hq : 0 ≤ goodNum n (j - 1 + 1) := of_decide_eq_true h
  simpa only [Nat.sub_add_cancel hj] using hq

end P2MSteinerCertificate

open ImprovedSteinerForest.Main.Certificate

theorem solution (n j : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 82) (hj : 1 ≤ j) (hjn : 2 * j ≤ n) :
    0 ≤ cG n j := by
  have hI := P2MSteinerCertificate.num_row_sound n j (P2MSteinerCertificate.finite_checked n hn hmax) hj hjn
  have hn0 : 0 < n := by omega
  have hIQ : (0 : ℚ) ≤ P2MSteinerCertificate.goodNum n j := by exact_mod_cast hI
  have hq : 0 ≤ P2MSteinerCertificate.cG n j := by
    rw [← P2MSteinerCertificate.goodNum_correct n j hn0]
    exact div_nonneg hIQ (le_of_lt (P2MSteinerCertificate.goodDen_pos n hn0))
  have hreal : 0 ≤ (P2MSteinerCertificate.cG n j : ℝ) := Rat.cast_nonneg.mpr hq
  simpa only [P2MSteinerCertificate.cG_cast] using hreal

#print axioms solution
