-- Prove2me | solution 1 for OrderTrotter.fact_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:35:02.920428+00:00
-- url     : https://prove2.me/submissions/096946ec-fca8-426c-a05c-0039d2551e4e

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient
import Definitions.hex_5c.hex_74.Def_OrderTrotter_Depth
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

open OrderTrotter

namespace Fact3Aux

open Matrix

/-! ### Exponentials of the path matrices -/

lemma exp_nil {k : ℕ} (x : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) (hx : x ^ m = 0) :
    NormedSpace.exp x = ∑ n ∈ Finset.range m, ((n.factorial : ℝ)⁻¹) • x ^ n := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) x]
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  rw [show n = m + (n - m) by omega, pow_add, hx, zero_mul, smul_zero]

lemma pathMat_mul_self (j : ℕ) : pathMat 4 j * pathMat 4 j = 0 := by
  unfold pathMat
  split_ifs with h
  · apply Matrix.single_mul_single_of_ne
    intro hne
    have := congrArg Fin.val hne
    simp at this
    omega
  · simp

lemma exp_gate (j : ℕ) (c : ℝ) :
    NormedSpace.exp (c • pathMat 4 j) = 1 + c • pathMat 4 j := by
  rw [exp_nil _ 2]
  · simp [Finset.sum_range_succ]
  · rw [smul_pow, pow_two (pathMat 4 j), pathMat_mul_self, smul_zero]

lemma vecMul_pathMat (w : Fin 6 → ℝ) (j : ℕ) (k : Fin 6) :
    (w ᵥ* pathMat 4 j) k =
      if h : (k : ℕ) = j ∧ 1 ≤ j then w ⟨j - 1, by have := k.isLt; omega⟩ else 0 := by
  unfold pathMat
  by_cases hj : 1 ≤ j ∧ j ≤ 4 + 1
  · rw [dif_pos hj]
    simp only [Matrix.vecMul, dotProduct, Matrix.single_apply]
    by_cases hk : (k : ℕ) = j ∧ 1 ≤ j
    · rw [dif_pos hk]
      rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
      · have : k = ⟨j, by omega⟩ := Fin.ext hk.1
        simp [this]
      · intro b _ hb
        have : ¬ ((⟨j - 1, by omega⟩ : Fin (4 + 2)) = b) := fun h => hb h.symm
        simp [this]
      · simp
    · rw [dif_neg hk]
      apply Finset.sum_eq_zero
      intro i _
      have : ¬ ((⟨j, by omega⟩ : Fin (4 + 2)) = k) := by
        intro h
        apply hk
        exact ⟨by rw [← h], hj.1⟩
      simp [this]
  · rw [dif_neg hj]
    simp only [Matrix.vecMul_zero, Pi.zero_apply]
    split_ifs with hk
    · exfalso
      apply hj
      have := k.isLt
      omega
    · rfl


/-! ### Coefficient lists and the symbolic row recursion -/

/-- Horner evaluation of a coefficient list at `m`. -/
def ev (m : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + m * ev m cs

/-- Coefficientwise sum of two coefficient lists. -/
def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a coefficient list. -/
def psmul (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: p => (a * c) :: psmul a p

/-- Multiplication of a coefficient list by the linear polynomial `a + b X`. -/
def plin (a b : ℚ) (p : List ℚ) : List ℚ := padd (psmul a p) (0 :: psmul b p)

lemma ev_padd (m : ℝ) : ∀ p q : List ℚ, ev m (padd p q) = ev m p + ev m q
  | [], q => by simp [padd, ev]
  | a :: p, [] => by simp [padd, ev]
  | a :: p, b :: q => by
      simp only [padd, ev, ev_padd m p q]
      push_cast
      ring

lemma ev_psmul (m : ℝ) (a : ℚ) : ∀ p : List ℚ, ev m (psmul a p) = a * ev m p
  | [] => by simp [psmul, ev]
  | c :: p => by
      simp only [psmul, ev, ev_psmul m a p]
      push_cast
      ring

lemma ev_plin (m : ℝ) (a b : ℚ) (p : List ℚ) :
    ev m (plin a b p) = ((a : ℝ) + b * m) * ev m p := by
  simp only [plin, ev_padd, ev, ev_psmul]
  push_cast
  ring

/-- One step of the symbolic row recursion: the gate `1 + (a + b X) Y_j`. -/
def sstep (v : Fin 6 → List ℚ) (g : ℕ × ℚ × ℚ) : Fin 6 → List ℚ :=
  fun k => if h : (k : ℕ) = g.1 ∧ 1 ≤ g.1 then
      padd (v k) (plin g.2.1 g.2.2 (v ⟨g.1 - 1, by have := k.isLt; omega⟩))
    else v k

/-- The symbolic first row of the identity. -/
def e0 : Fin 6 → List ℚ := fun k => if (k : ℕ) = 0 then [1] else []

lemma step_eq (m : ℝ) (v : Fin 6 → List ℚ) (g : ℕ × ℚ × ℚ) :
    (fun k => ev m (sstep v g k)) =
      (fun k => ev m (v k)) ᵥ* NormedSpace.exp (((g.2.1 : ℝ) + g.2.2 * m) • pathMat 4 g.1) := by
  rw [exp_gate, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul_pathMat]
  unfold sstep
  split_ifs with h
  · rw [ev_padd, ev_plin]
  · simp

lemma fold_eq (m : ℝ) : ∀ (gs : List (ℕ × ℚ × ℚ)) (v : Fin 6 → List ℚ),
    List.foldl (fun w g => w ᵥ* NormedSpace.exp (g.2 • pathMat 4 g.1)) (fun k => ev m (v k))
        (gs.map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * m))) =
      fun k => ev m (List.foldl sstep v gs k)
  | [], v => rfl
  | g :: gs, v => by
      simp only [List.map_cons, List.foldl_cons]
      rw [← step_eq]
      exact fold_eq m gs (sstep v g)

lemma vecMul_listProd {n : ℕ} (G : (ℕ × ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    ∀ (gs : List (ℕ × ℝ)) (v : Fin n → ℝ),
      v ᵥ* (gs.map G).prod = gs.foldl (fun w g => w ᵥ* G g) v
  | [], v => by simp
  | g :: gs, v => by
      simp only [List.map_cons, List.prod_cons, List.foldl_cons]
      rw [← Matrix.vecMul_vecMul, vecMul_listProd G gs]


/-! ### The gate list of the fourth-order formula -/

/-- One second-order block, with every coefficient equal to `(a + b X) / 2`. -/
def blk (a b : ℚ) (s : List ℕ) : List (ℕ × ℚ × ℚ) :=
  (s ++ s.reverse).map (fun j => (j, a / 2, b / 2))

/-- The symbolic gate list of `S^{(4)}`: coefficients `X/2, X/2, (1 - 4X)/2, X/2, X/2`. -/
def gsym (s : List ℕ) : List (ℕ × ℚ × ℚ) :=
  blk 0 1 s ++ blk 0 1 s ++ blk 1 (-4) s ++ blk 0 1 s ++ blk 0 1 s

lemma scale_blk (m c : ℝ) (a b : ℚ)
    (hc : c * (1 / 2) = ((a / 2 : ℚ) : ℝ) + ((b / 2 : ℚ) : ℝ) * m) (s : List ℕ) :
    scaleList c (suzuki2List s) =
      (blk a b s).map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * m)) := by
  simp only [scaleList, suzuki2List, blk, List.map_append, List.map_map]
  congr 1 <;>
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    exact Prod.ext rfl hc

lemma suzukiList_four (s : List ℕ) :
    suzukiList 4 s = (gsym s).map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * suzukiMu 4)) := by
  have h1 := scale_blk (suzukiMu 4) (suzukiMu 4) 0 1 (by push_cast; ring) s
  have h2 := scale_blk (suzukiMu 4) (1 - 4 * suzukiMu 4) 1 (-4) (by push_cast; ring) s
  show suzukiListAux s 1 = _
  simp only [suzukiListAux, gsym, List.map_append]
  rw [show 2 * 0 + 4 = 4 from rfl, h1, h2]

/-! ### The exponential of the sum of the path matrices -/

/-- The rational shift matrix. -/
def Nq : Matrix (Fin 6) (Fin 6) ℚ := fun i j => if (j : ℕ) = i + 1 then 1 else 0

lemma sum_pathMat : (∑ i ∈ Finset.Icc 1 (4 + 1), pathMat 4 i) = Nq.map (Rat.castHom ℝ) := by
  ext a b
  rw [Matrix.sum_apply]
  have : Finset.Icc 1 (4 + 1) = {1, 2, 3, 4, 5} := by decide
  rw [this]
  fin_cases a <;> fin_cases b <;> simp [pathMat, Nq]

lemma Nq_pow_entries : ((Nq ^ 0) 0 5 = 0 ∧ (Nq ^ 1) 0 5 = 0 ∧ (Nq ^ 2) 0 5 = 0 ∧
    (Nq ^ 3) 0 5 = 0 ∧ (Nq ^ 4) 0 5 = 0 ∧ (Nq ^ 5) 0 5 = 1) := by
  decide +kernel

lemma Nq_pow_six : Nq ^ 6 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma exp_entry :
    NormedSpace.exp (∑ i ∈ Finset.Icc 1 (4 + 1), pathMat 4 i) 0 (Fin.last (4 + 1)) = 1 / 120 := by
  rw [sum_pathMat, exp_nil _ 6 (by rw [← Matrix.map_pow, Nq_pow_six]; simp)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ← Matrix.map_pow, Matrix.map_apply,
    Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Nq_pow_entries
  have hl : (Fin.last (4 + 1) : Fin (4 + 2)) = 5 := rfl
  rw [hl]
  simp [h1, h2, h3, h4, h5, Nat.factorial]

/-! ### `f_4` as the evaluation of a coefficient list -/

lemma fP_eq (c' : Fin 4 → Bool) :
    fP 4 c' = ev (suzukiMu 4) (List.foldl sstep e0 (gsym (seqOfPattern (ofFin c') 4)) 5) -
      1 / 120 := by
  unfold fP
  rw [exp_entry, suzukiList_four]
  congr 1
  have := vecMul_listProd (fun g => NormedSpace.exp (g.2 • pathMat 4 g.1))
    ((gsym (seqOfPattern (ofFin c') 4)).map (fun g => (g.1, (g.2.1 : ℝ) + g.2.2 * suzukiMu 4)))
    (Pi.single 0 1)
  rw [Matrix.single_one_vecMul] at this
  have h0 : (Pi.single 0 1 : Fin 6 → ℝ) = fun k => ev (suzukiMu 4) (e0 k) := by
    ext k
    fin_cases k <;> simp [e0, ev]
  rw [h0, fold_eq] at this
  exact congrFun this (Fin.last (4 + 1))

/-! ### Numerics -/

/-- The cube root `4^{1/3}`. -/
noncomputable def rr : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3)

lemma rr_cube : rr ^ 3 = 4 := by
  unfold rr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

lemma rr_pos : 0 < rr := Real.rpow_pos_of_pos (by norm_num) _

lemma rr_lo : (1587401051968 / 10 ^ 12 : ℝ) < rr := by
  by_contra h
  push Not at h
  have := pow_le_pow_left₀ rr_pos.le h 3
  rw [rr_cube] at this
  norm_num at this

lemma rr_hi : rr < 1587401051969 / 10 ^ 12 := by
  by_contra h
  push Not at h
  have := pow_le_pow_left₀ (by norm_num) h 3
  rw [rr_cube] at this
  norm_num at this

lemma mu_eq : suzukiMu 4 = (16 + 4 * rr + rr ^ 2) / 60 := by
  have hr3 := rr_cube
  have hhi := rr_hi
  have h1 : suzukiMu 4 = (4 - rr)⁻¹ := by
    unfold suzukiMu rr
    rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]
  have h4 : (4 : ℝ) - rr ≠ 0 := by
    intro h
    norm_num at hhi
    linarith
  rw [h1, eq_div_iff (by norm_num : (60:ℝ) ≠ 0), inv_mul_eq_iff_eq_mul₀ h4]
  linear_combination hr3

def L1 : List ℚ := [1/16, -3/4, 4, -21/2, 16, -51/4]

lemma val1 : ev (suzukiMu 4) L1 - 1 / 120 = (-37/112500) + (-313/1800000) * rr + (-29/225000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L1, ev]
  push_cast
  linear_combination ((-17/1036800000) * rr ^ 7 + (-17/51840000) * rr ^ 6 + (-7/2592000) * rr ^ 5 + (-1019/86400000) * rr ^ 4 + (-107/2592000) * rr ^ 3 + (-3017/16200000) * rr ^ 2 + (-40177/64800000) * rr ^ 1 + (-319/360000) * rr ^ 0) * rr_cube

lemma bound1 : |ev (suzukiMu 4) L1 - 1 / 120 - (-0.0009297)| ≤ 5e-8 := by
  rw [val1]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

def L2 : List ℚ := [0, 1/4, -5/2, 45/4, -47/2, 37/2]

lemma val2 : ev (suzukiMu 4) L2 - 1 / 120 = (-17/50000) + (-109/900000) * rr + (49/900000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L2, ev]
  push_cast
  linear_combination ((37/1555200000) * rr ^ 7 + (37/77760000) * rr ^ 6 + (101/25920000) * rr ^ 5 + (6517/388800000) * rr ^ 4 + (59/1555200) * rr ^ 3 + (851/32400000) * rr ^ 2 + (-6023/97200000) * rr ^ 1 + (-829/9720000) * rr ^ 0) * rr_cube

lemma bound2 : |ev (suzukiMu 4) L2 - 1 / 120 - (-0.0003951)| ≤ 5e-8 := by
  rw [val2]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

def L3 : List ℚ := [0, 0, 1, -13/2, 15, -23/2]

lemma val3 : ev (suzukiMu 4) L3 - 1 / 120 = (301/225000) + (59/100000) * rr + (67/450000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L3, ev]
  push_cast
  linear_combination ((-23/1555200000) * rr ^ 7 + (-23/77760000) * rr ^ 6 + (-31/12960000) * rr ^ 5 + (-3863/388800000) * rr ^ 4 + (-1/60750) * rr ^ 3 + (683/16200000) * rr ^ 2 + (24577/97200000) * rr ^ 1 + (56/151875) * rr ^ 0) * rr_cube

lemma bound3 : |ev (suzukiMu 4) L3 - 1 / 120 - (0.002650)| ≤ 5e-7 := by
  rw [val3]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

def L4 : List ℚ := [0, 0, 1, -7, 17, -14]

lemma val4 : ev (suzukiMu 4) L4 - 1 / 120 = (-449/225000) + (-211/225000) * rr + (-61/150000) * rr ^ 2 := by
  rw [mu_eq]
  simp only [L4, ev]
  push_cast
  linear_combination ((-7/388800000) * rr ^ 7 + (-7/19440000) * rr ^ 6 + (-13/4320000) * rr ^ 5 + (-1327/97200000) * rr ^ 4 + (-61/1944000) * rr ^ 3 + (11/5400000) * rr ^ 2 + (4223/24300000) * rr ^ 1 + (107/486000) * rr ^ 0) * rr_cube

lemma bound4 : |ev (suzukiMu 4) L4 - 1 / 120 - (-0.004509)| ≤ 5e-7 := by
  rw [val4]
  have hlo := rr_lo
  have hhi := rr_hi
  have hpos := rr_pos
  have h2lo : (1587401051968 / 10 ^ 12 : ℝ) ^ 2 < rr ^ 2 := by nlinarith
  have h2hi : rr ^ 2 < (1587401051969 / 10 ^ 12 : ℝ) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith


lemma L_0000 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, false, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_0001 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, false, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_0010 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, true, false]) 4)) 5 = L3 := by
  decide +kernel

lemma L_0011 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, false, true, true]) 4)) 5 = L3 := by
  decide +kernel

lemma L_0100 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, false, false]) 4)) 5 = L2 := by
  decide +kernel

lemma L_0101 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, false, true]) 4)) 5 = L4 := by
  decide +kernel

lemma L_0110 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, true, false]) 4)) 5 = L2 := by
  decide +kernel

lemma L_0111 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![false, true, true, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_1000 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, false, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_1001 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, false, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_1010 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, true, false]) 4)) 5 = L3 := by
  decide +kernel

lemma L_1011 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, false, true, true]) 4)) 5 = L3 := by
  decide +kernel

lemma L_1100 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, false, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_1101 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, false, true]) 4)) 5 = L2 := by
  decide +kernel

lemma L_1110 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, true, false]) 4)) 5 = L1 := by
  decide +kernel

lemma L_1111 : List.foldl sstep e0 (gsym (seqOfPattern (ofFin ![true, true, true, true]) 4)) 5 = L1 := by
  decide +kernel

/-- Enclosures of the four values. -/
lemma absX1 : (92965 / 100000000 : ℝ) ≤ |ev (suzukiMu 4) L1 - 1 / 120| ∧
    |ev (suzukiMu 4) L1 - 1 / 120| ≤ 92975 / 100000000 := by
  have h := bound1
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_neg (by linarith)]
  constructor <;> linarith

lemma absX2 : (39505 / 100000000 : ℝ) ≤ |ev (suzukiMu 4) L2 - 1 / 120| ∧
    |ev (suzukiMu 4) L2 - 1 / 120| ≤ 39515 / 100000000 := by
  have h := bound2
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_neg (by linarith)]
  constructor <;> linarith

lemma absX3 : (26495 / 10000000 : ℝ) ≤ |ev (suzukiMu 4) L3 - 1 / 120| ∧
    |ev (suzukiMu 4) L3 - 1 / 120| ≤ 26505 / 10000000 := by
  have h := bound3
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_pos (by linarith)]
  constructor <;> linarith

lemma absX4 : (45085 / 10000000 : ℝ) ≤ |ev (suzukiMu 4) L4 - 1 / 120| ∧
    |ev (suzukiMu 4) L4 - 1 / 120| ≤ 45095 / 10000000 := by
  have h := bound4
  rw [abs_le] at h
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_of_neg (by linarith)]
  constructor <;> linarith

/-- A potential on the states `{0,1}^3` of the de Bruijn graph of windows. -/
noncomputable def phi : Bool → Bool → Bool → ℝ
  | false, false, false => 64 / 100000
  | false, false, true => 0
  | false, true, false => 139 / 100000
  | false, true, true => 161 / 100000
  | true, false, false => 75 / 100000
  | true, false, true => 0
  | true, true, false => 86 / 100000
  | true, true, true => 97 / 100000

lemma phi_nonneg (a b c : Bool) : 0 ≤ phi a b c := by
  cases a <;> cases b <;> cases c <;> simp only [phi] <;> norm_num

lemma phi_le (a b c : Bool) : phi a b c ≤ 161 / 100000 := by
  cases a <;> cases b <;> cases c <;> simp only [phi] <;> norm_num

/-- The potential inequality on each of the sixteen windows. -/
lemma window_ineq (b0 b1 b2 b3 : Bool) :
    |fP 4 ![true, true, true, true]| + phi b1 b2 b3 - phi b0 b1 b2 ≤
      |fP 4 ![b0, b1, b2, b3]| := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · simp only [fP_eq, L_1111, L_0000, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0001, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0010, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0011, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0100, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0101, phi]
    have h1 := absX1
    have hk := absX4
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0110, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_0111, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1000, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1001, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1010, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1011, phi]
    have h1 := absX1
    have hk := absX3
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1100, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1101, phi]
    have h1 := absX1
    have hk := absX2
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1110, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]
  · simp only [fP_eq, L_1111, L_1111, phi]
    have h1 := absX1
    have hk := absX1
    linarith [h1.1, h1.2, hk.1, hk.2]

end Fact3Aux

namespace F2

open Matrix

/-- The path matrices for `p = 2`, viewed as `4 × 4` matrices. -/
noncomputable def P4 (j : ℕ) : Matrix (Fin 4) (Fin 4) ℝ := pathMat 2 j

lemma P4_mul_self (j : ℕ) : P4 j * P4 j = 0 := by
  unfold P4 pathMat
  split_ifs with h
  · apply Matrix.single_mul_single_of_ne
    intro hne
    have := congrArg Fin.val hne
    simp at this
    omega
  · simp

lemma exp_gate4 (j : ℕ) (c : ℝ) :
    NormedSpace.exp (c • P4 j) = 1 + c • P4 j := by
  rw [Fact3Aux.exp_nil _ 2]
  · simp [Finset.sum_range_succ]
  · rw [smul_pow, pow_two (P4 j), P4_mul_self, smul_zero]

noncomputable def N4 : Matrix (Fin 4) (Fin 4) ℝ := !![0,1,0,0; 0,0,1,0; 0,0,0,1; 0,0,0,0]

lemma sumP4 : (∑ i ∈ Finset.Icc 1 3, P4 i) = N4 := by
  ext i j
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]
  fin_cases i <;> fin_cases j <;> simp [P4, pathMat, N4, Finset.sum_insert, Matrix.add_apply]

lemma N4_sq : N4 ^ 2 = !![0,0,1,0; 0,0,0,1; 0,0,0,0; 0,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, sq, Matrix.mul_apply, Fin.sum_univ_four]

lemma N4_cube : N4 ^ 3 = !![0,0,0,1; 0,0,0,0; 0,0,0,0; 0,0,0,0] := by
  rw [pow_succ, N4_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, Matrix.mul_apply, Fin.sum_univ_four]

lemma N4_four : N4 ^ 4 = 0 := by
  rw [pow_succ, N4_cube]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N4, Matrix.mul_apply, Fin.sum_univ_four]

lemma expN_entry : NormedSpace.exp (∑ i ∈ Finset.Icc 1 3, P4 i) 0 3 = 1 / 6 := by
  rw [sumP4, Fact3Aux.exp_nil N4 4 N4_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, N4_sq, N4_cube, Matrix.add_apply,
    Matrix.smul_apply, zero_add]
  simp [N4, Nat.factorial]

lemma fP2_eq (c' : Fin 2 → Bool) : fP 2 c' =
    ((suzukiList 2 (seqOfPattern (ofFin c') 2)).map
        (fun g => NormedSpace.exp (g.2 • P4 g.1))).prod 0 3 -
      NormedSpace.exp (∑ i ∈ Finset.Icc 1 3, P4 i) 0 3 := rfl

/-- The rational version of `P4`. -/
def Pq (j : ℕ) : Matrix (Fin 4) (Fin 4) ℚ :=
  if h : 1 ≤ j ∧ j ≤ 3 then Matrix.single ⟨j - 1, by omega⟩ ⟨j, by omega⟩ 1 else 0

/-- The rational gate `1 + ½ P_j`. -/
def Gq (j : ℕ) : Matrix (Fin 4) (Fin 4) ℚ := 1 + (1 / 2 : ℚ) • Pq j

lemma Gq_map (j : ℕ) :
    (Gq j).map (Rat.castHom ℝ) = NormedSpace.exp ((1 / 2 : ℝ) • P4 j) := by
  rw [exp_gate4]
  ext a b
  by_cases h : 1 ≤ j ∧ j ≤ 3
  · have h' : 1 ≤ j ∧ j ≤ 2 + 1 := h
    simp [Gq, Pq, P4, pathMat, h, h', Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> norm_num
  · have h' : ¬ (1 ≤ j ∧ j ≤ 2 + 1) := h
    simp [Gq, Pq, P4, pathMat, h, h', Matrix.one_apply]
    split_ifs <;> norm_num

lemma fP2_ff : fP 2 ![false, false] = 1 / 12 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![false, false]) 2) = [(3, 1 / 2), (2, 1 / 2), (1, 1 / 2), (1, 1 / 2), (2, 1 / 2), (3, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 3 * (Gq 2 * (Gq 1 * (Gq 1 * (Gq 2 * Gq 3))))) 0 3 = (1/4 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma fP2_ft : fP 2 ![false, true] = -1 / 6 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![false, true]) 2) = [(2, 1 / 2), (1, 1 / 2), (3, 1 / 2), (3, 1 / 2), (1, 1 / 2), (2, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 2 * (Gq 1 * (Gq 3 * (Gq 3 * (Gq 1 * Gq 2))))) 0 3 = (0 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma fP2_tf : fP 2 ![true, false] = 1 / 12 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![true, false]) 2) = [(3, 1 / 2), (1, 1 / 2), (2, 1 / 2), (2, 1 / 2), (1, 1 / 2), (3, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 3 * (Gq 1 * (Gq 2 * (Gq 2 * (Gq 1 * Gq 3))))) 0 3 = (1/4 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma fP2_tt : fP 2 ![true, true] = 1 / 12 := by
  rw [fP2_eq, expN_entry]
  have hl : suzukiList 2 (seqOfPattern (ofFin ![true, true]) 2) = [(1, 1 / 2), (2, 1 / 2), (3, 1 / 2), (3, 1 / 2), (2, 1 / 2), (1, 1 / 2)] := by
    simp [suzukiList, suzukiListAux, suzuki2List, seqOfPattern, ofFin]
  have hq : (Gq 1 * (Gq 2 * (Gq 3 * (Gq 3 * (Gq 2 * Gq 1))))) 0 3 = (1/4 : ℚ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← Gq_map,
    ← Matrix.map_mul]
  rw [Matrix.map_apply, hq]
  norm_num

lemma vec2 (c : Fin 2 → Bool) : c = ![c 0, c 1] := by
  ext i; fin_cases i <;> rfl

lemma abs_fP2_ge (c : Fin 2 → Bool) : 1 / 12 ≤ |fP 2 c| := by
  rw [vec2 c]
  cases c 0 <;> cases c 1
  · rw [fP2_ff]; norm_num [abs_of_pos]
  · rw [fP2_ft]; norm_num [abs_of_neg]
  · rw [fP2_tf]; norm_num [abs_of_pos]
  · rw [fP2_tt]; norm_num [abs_of_pos]

lemma fP2_true : fP 2 (fun _ => true) = 1 / 12 := by
  rw [show (fun _ => true : Fin 2 → Bool) = ![true, true] by ext i; fin_cases i <;> rfl, fP2_tt]

lemma fP2_false : fP 2 (fun _ => false) = 1 / 12 := by
  rw [show (fun _ => false : Fin 2 → Bool) = ![false, false] by ext i; fin_cases i <;> rfl, fP2_ff]

end F2


namespace F5Aux

open Fact3Aux F2

/-! ### Window values -/

/-- A `0 → 1` step of `c` at position `t`. -/
noncomputable def T (c : ℕ → Bool) (t : ℕ) : ℝ := if c t = false ∧ c (t + 1) = true then 1 else 0

/-- The window `0101` at position `j`. -/
noncomputable def Q (c : ℕ → Bool) (j : ℕ) : ℝ :=
  if c j = false ∧ c (j + 1) = true ∧ c (j + 2) = false ∧ c (j + 3) = true then 1 else 0

lemma T_nonneg (c : ℕ → Bool) (t : ℕ) : 0 ≤ T c t := by unfold T; split_ifs <;> norm_num

lemma T_le_one (c : ℕ → Bool) (t : ℕ) : T c t ≤ 1 := by unfold T; split_ifs <;> norm_num

lemma Q_nonneg (c : ℕ → Bool) (j : ℕ) : 0 ≤ Q c j := by unfold Q; split_ifs <;> norm_num

noncomputable def wA : ℝ := |ev (suzukiMu 4) L1 - 1 / 120|
noncomputable def wB : ℝ := |ev (suzukiMu 4) L2 - 1 / 120|
noncomputable def wC : ℝ := |ev (suzukiMu 4) L3 - 1 / 120|
noncomputable def wD : ℝ := |ev (suzukiMu 4) L4 - 1 / 120|

lemma substr_four (c : ℕ → Bool) (j : ℕ) :
    substr c j 4 = ![c j, c (j + 1), c (j + 2), c (j + 3)] := by
  ext i; fin_cases i <;> rfl

lemma substr_two (c : ℕ → Bool) (j : ℕ) : substr c j 2 = ![c j, c (j + 1)] := by
  ext i; fin_cases i <;> rfl

lemma win4 (c : ℕ → Bool) (j : ℕ) :
    |fP 4 (substr c j 4)| = wA + (wB - wA) * (T c j + T c (j + 2)) + (wC - wA) * T c (j + 1) +
      (wD - 2 * wB + wA) * Q c j := by
  rw [substr_four]
  unfold T Q
  rcases hb0 : c j with _ | _ <;> rcases hb1 : c (j + 1) with _ | _ <;>
    rcases hb2 : c (j + 2) with _ | _ <;> rcases hb3 : c (j + 3) with _ | _ <;>
    simp only [show j + 1 + 1 = j + 2 by omega, show j + 2 + 1 = j + 3 by omega, hb0, hb1, hb2, hb3,
      fP_eq, L_0000, L_0001, L_0010, L_0011, L_0100, L_0101, L_0110, L_0111, L_1000, L_1001,
      L_1010, L_1011, L_1100, L_1101, L_1110, L_1111, wA, wB, wC, wD] <;> norm_num <;> ring

lemma win2 (c : ℕ → Bool) (j : ℕ) : |fP 2 (substr c j 2)| = 1 / 12 + (1 / 12) * T c j := by
  rw [substr_two]
  unfold T
  rcases hb0 : c j with _ | _ <;> rcases hb1 : c (j + 1) with _ | _ <;>
    simp only [fP2_ff, fP2_ft, fP2_tf, fP2_tt] <;> norm_num

/-! ### Patterns without long constant runs -/

/-- Every constant segment of `c` inside `[1, M]` has length at most `d − 1`. -/
def RC (c : ℕ → Bool) (M d : ℕ) : Prop :=
  ∀ j l, 1 ≤ j → j ≤ l → l ≤ M → (∀ i ∈ Finset.Icc j l, c i = c j) → l + 1 ≤ j + (d - 1)

lemma block (c : ℕ → Bool) (M d : ℕ) (hd : 2 ≤ d) (hrc : RC c M d) (s : ℕ) (hs : 1 ≤ s)
    (hsM : s + 2 * (d - 1) ≤ M) : 1 ≤ ∑ t ∈ Finset.Ico s (s + 2 * (d - 1)), T c t := by
  by_contra hlt
  push Not at hlt
  have hz : ∀ t ∈ Finset.Ico s (s + 2 * (d - 1)), T c t = 0 := by
    intro t ht
    by_contra hne
    have h1 : T c t = 1 := by
      unfold T at hne ⊢
      split_ifs at hne ⊢ with h
      · rfl
      · exact absurd rfl hne
    have := Finset.single_le_sum (fun i _ => T_nonneg c i) ht
    linarith
  have hno : ∀ t, s ≤ t → t < s + 2 * (d - 1) → ¬ (c t = false ∧ c (t + 1) = true) := by
    intro t h1 h2 hc
    have := hz t (Finset.mem_Ico.mpr ⟨h1, h2⟩)
    unfold T at this
    rw [if_pos hc] at this
    norm_num at this
  rcases hm : c (s + d - 1) with _ | _
  · -- `false` propagates forward
    have hf : ∀ k, k ≤ d - 1 → c (s + d - 1 + k) = false := by
      intro k
      induction k with
      | zero => intro _; simpa using hm
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hno (s + d - 1 + k) (by omega) (by omega)
        rw [h1] at h2
        rw [show s + d - 1 + (k + 1) = s + d - 1 + k + 1 by omega]
        cases hc : c (s + d - 1 + k + 1)
        · rfl
        · exact absurd ⟨rfl, hc⟩ h2
    have := hrc (s + d - 1) (s + d - 1 + (d - 1)) (by omega) (by omega) (by omega) (by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [show i = s + d - 1 + (i - (s + d - 1)) by omega, hf _ (by omega)]
      simpa using hm.symm)
    omega
  · -- `true` propagates backward
    have ht : ∀ k, k ≤ d - 1 → c (s + d - 1 - k) = true := by
      intro k
      induction k with
      | zero => intro _; simpa using hm
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hno (s + d - 1 - (k + 1)) (by omega) (by omega)
        rw [show s + d - 1 - (k + 1) + 1 = s + d - 1 - k by omega, h1] at h2
        cases hc : c (s + d - 1 - (k + 1))
        · exact absurd ⟨hc, rfl⟩ h2
        · rfl
    have := hrc s (s + d - 1) (by omega) (by omega) (by omega) (by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [show i = s + d - 1 - (s + d - 1 - i) by omega, ht _ (by omega),
        show s = s + d - 1 - (d - 1) by omega, ht _ le_rfl])
    omega

lemma count_blocks (c : ℕ → Bool) (M d : ℕ) (hd : 2 ≤ d) (hrc : RC c M d) (a : ℕ) (ha : 1 ≤ a) :
    ∀ k : ℕ, a + k * (2 * (d - 1)) ≤ M →
      (k : ℝ) ≤ ∑ t ∈ Finset.Ico a (a + k * (2 * (d - 1))), T c t
  | 0 => by intro _; simp
  | k + 1 => by
      intro hk
      have ih := count_blocks c M d hd hrc a ha k (by nlinarith)
      rw [show a + (k + 1) * (2 * (d - 1)) = a + k * (2 * (d - 1)) + 2 * (d - 1) by ring,
        ← Finset.sum_Ico_consecutive _ (show a ≤ a + k * (2 * (d - 1)) by omega)
          (show a + k * (2 * (d - 1)) ≤ a + k * (2 * (d - 1)) + 2 * (d - 1) by omega)]
      have hb := block c M d hd hrc (a + k * (2 * (d - 1))) (by omega) (by nlinarith)
      push_cast
      linarith

lemma count_lower (c : ℕ → Bool) (M d : ℕ) (hd : 2 ≤ d) (hrc : RC c M d) (a L : ℕ) (ha : 1 ≤ a)
    (haL : a + L ≤ M) :
    (L : ℝ) / (2 * ((d : ℝ) - 1)) - 1 ≤ ∑ t ∈ Finset.Ico a (a + L), T c t := by
  have hP : 0 < 2 * (d - 1) := by omega
  set k := L / (2 * (d - 1)) with hk
  have hkL : k * (2 * (d - 1)) ≤ L := Nat.div_mul_le_self L _
  have h1 := count_blocks c M d hd hrc a ha k (by omega)
  have h2 : ∑ t ∈ Finset.Ico a (a + k * (2 * (d - 1))), T c t ≤ ∑ t ∈ Finset.Ico a (a + L), T c t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
      (fun i _ _ => T_nonneg c i)
  have h3 : (L : ℝ) / (2 * ((d : ℝ) - 1)) - 1 ≤ k := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hpos : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by linarith
    rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
    have hmod := Nat.div_add_mod L (2 * (d - 1))
    have hlt := Nat.mod_lt L hP
    have hcast : ((2 * (d - 1) : ℕ) : ℝ) = 2 * ((d : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    have e1 : (L : ℝ) = ((2 * (d - 1) : ℕ) : ℝ) * (k : ℝ) + ((L % (2 * (d - 1)) : ℕ) : ℝ) := by
      rw [hk]; exact_mod_cast hmod.symm
    have e2 : ((L % (2 * (d - 1)) : ℕ) : ℝ) < ((2 * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [hcast] at e1 e2
    nlinarith
  linarith

/-! ### The wave patterns -/

lemma wave_eq (d : ℕ) (b : Bool) (k : ℕ) :
    wave d b k = if ((k - 1) / (d - 1)) % 2 = 0 then b else !b := rfl

/-- Blocks of consecutive positions. -/
lemma blk_step (D t : ℕ) (hD : 0 < D) (ht : 1 ≤ t) :
    (t / D = (t - 1) / D) ∨ (t = D * ((t - 1) / D + 1) ∧ t / D = (t - 1) / D + 1) := by
  have hdm := Nat.div_add_mod (t - 1) D
  have hr := Nat.mod_lt (t - 1) hD
  have hsub : t - 1 + 1 = t := Nat.sub_add_cancel ht
  generalize hq : (t - 1) / D = q at hdm ⊢
  generalize hrr : (t - 1) % D = r at hdm hr
  have ht' : t = D * q + r + 1 := by rw [← hsub, ← hdm]
  by_cases hr1 : r + 1 < D
  · left
    apply Nat.div_eq_of_lt_le
    · rw [ht']; nlinarith
    · rw [ht']; nlinarith
  · right
    have ht2 : t = D * (q + 1) := by
      have : r + 1 = D := by omega
      rw [ht', Nat.mul_add, Nat.mul_one, ← this]; ring
    refine ⟨ht2, ?_⟩
    rw [ht2, Nat.mul_div_cancel_left _ hD]

lemma wave_T (d : ℕ) (b : Bool) (hd : 2 ≤ d) (t : ℕ)
    (h : wave d b t = false ∧ wave d b (t + 1) = true) :
    ∃ q, t = (d - 1) * (q + 1) ∧ q % 2 = (if b then 1 else 0) := by
  have hD : 0 < d - 1 := by omega
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exfalso
    rw [wave_eq, wave_eq] at h
    simp at h
  · have hstep := blk_step (d - 1) t hD ht
    rw [wave_eq, wave_eq, show t + 1 - 1 = t by omega] at h
    rcases hstep with he | ⟨he, he'⟩
    · rw [he] at h
      exfalso
      obtain ⟨h1, h2⟩ := h
      split_ifs at h1 h2 <;> simp_all
    · refine ⟨(t - 1) / (d - 1), he, ?_⟩
      rw [he'] at h
      obtain ⟨h1, h2⟩ := h
      have hpar : ((t - 1) / (d - 1) + 1) % 2 = 0 ↔ ¬ ((t - 1) / (d - 1)) % 2 = 0 := by omega
      by_cases hq : ((t - 1) / (d - 1)) % 2 = 0
      · rw [if_pos hq] at h1
        rw [if_neg (hpar.not.mpr (not_not.mpr hq))] at h2
        subst h1
        simp only [Bool.false_eq_true, if_false]
        exact hq
      · rw [if_neg hq] at h1
        rw [if_pos (hpar.mpr hq)] at h2
        cases b
        · simp at h2
        · simp only [if_true]
          omega

lemma wave_sep (d : ℕ) (b : Bool) (hd : 2 ≤ d) (t t' : ℕ)
    (h : wave d b t = false ∧ wave d b (t + 1) = true)
    (h' : wave d b t' = false ∧ wave d b (t' + 1) = true) (hlt : t < t') :
    t + 2 * (d - 1) ≤ t' := by
  obtain ⟨q, hq, hqp⟩ := wave_T d b hd t h
  obtain ⟨q', hq', hqp'⟩ := wave_T d b hd t' h'
  have hD : 0 < d - 1 := by omega
  have hlt' : q < q' := by
    by_contra hc
    push Not at hc
    have : (d - 1) * (q' + 1) ≤ (d - 1) * (q + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h2 : q + 2 ≤ q' := by
    by_contra hc
    have : q' = q + 1 := by omega
    rw [this] at hqp'
    split_ifs at hqp hqp' <;> omega
  have : (d - 1) * (q + 1) + (d - 1) * 2 ≤ (d - 1) * (q' + 1) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

lemma wave_RC (d : ℕ) (b : Bool) (hd : 2 ≤ d) (M : ℕ) : RC (wave d b) M d := by
  intro j l hj hjl hlM hconst
  by_contra hc
  push Not at hc
  have hD : 0 < d - 1 := by omega
  have hdm := Nat.div_add_mod (j - 1) (d - 1)
  have hr := Nat.mod_lt (j - 1) hD
  generalize hq : (j - 1) / (d - 1) = q at hdm
  generalize hrr : (j - 1) % (d - 1) = r at hdm hr
  have hk' : (d - 1) * (q + 1) = (d - 1) * q + (d - 1) := by ring
  have hkj : j ≤ (d - 1) * (q + 1) := by omega
  have hkl : (d - 1) * (q + 1) + 1 ≤ l := by omega
  have hb1 : ((d - 1) * (q + 1) - 1) / (d - 1) = q := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm q]; omega
    · rw [Nat.succ_mul, Nat.mul_comm q]; omega
  have hb2 : ((d - 1) * (q + 1) + 1 - 1) / (d - 1) = q + 1 := by
    rw [show (d - 1) * (q + 1) + 1 - 1 = (d - 1) * (q + 1) by omega, Nat.mul_div_cancel_left _ hD]
  have e1 := hconst ((d - 1) * (q + 1)) (Finset.mem_Icc.mpr ⟨hkj, by omega⟩)
  have e2 := hconst ((d - 1) * (q + 1) + 1) (Finset.mem_Icc.mpr ⟨by omega, hkl⟩)
  rw [← e2, wave_eq, wave_eq, hb1, hb2] at e1
  by_cases hq2 : q % 2 = 0
  · rw [if_pos hq2, if_neg (by omega)] at e1
    cases b <;> simp at e1
  · rw [if_neg hq2, if_pos (by omega)] at e1
    cases b <;> simp at e1

lemma sum_T_eq_card (c : ℕ → Bool) (S : Finset ℕ) :
    ∑ t ∈ S, T c t = ((S.filter (fun t => c t = false ∧ c (t + 1) = true)).card : ℝ) := by
  unfold T
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma wave_count (d : ℕ) (b : Bool) (hd : 2 ≤ d) (a L : ℕ) :
    ∑ t ∈ Finset.Ico a (a + L), T (wave d b) t ≤ (L : ℝ) / (2 * ((d : ℝ) - 1)) + 1 := by
  have hP : 0 < 2 * (d - 1) := by omega
  rw [sum_T_eq_card]
  have hcard : ((Finset.Ico a (a + L)).filter
      (fun t => wave d b t = false ∧ wave d b (t + 1) = true)).card ≤ L / (2 * (d - 1)) + 1 := by
    have := Finset.card_le_card_of_injOn (fun t => (t - a) / (2 * (d - 1)))
      (s := (Finset.Ico a (a + L)).filter (fun t => wave d b t = false ∧ wave d b (t + 1) = true))
      (t := Finset.range (L / (2 * (d - 1)) + 1)) ?_ ?_
    · simpa using this
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at ht
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (t - a) / (2 * (d - 1)) ≤ L / (2 * (d - 1)) := Nat.div_le_div_right (by omega)
      omega
    · intro t ht t' ht' heq
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at ht ht'
      simp only at heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hs := wave_sep d b hd t t' ht.2 ht'.2 hlt
        have : (t - a) / (2 * (d - 1)) + 1 ≤ (t' - a) / (2 * (d - 1)) := by
          rw [← Nat.add_div_right _ hP]
          exact Nat.div_le_div_right (by omega)
        omega
      · have hs := wave_sep d b hd t' t ht'.2 ht.2 hlt
        have : (t' - a) / (2 * (d - 1)) + 1 ≤ (t - a) / (2 * (d - 1)) := by
          rw [← Nat.add_div_right _ hP]
          exact Nat.div_le_div_right (by omega)
        omega
  have h1 : (((Finset.Ico a (a + L)).filter
      (fun t => wave d b t = false ∧ wave d b (t + 1) = true)).card : ℝ) ≤
      ((L / (2 * (d - 1)) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have h2 : ((L / (2 * (d - 1)) : ℕ) : ℝ) ≤ (L : ℝ) / (2 * ((d : ℝ) - 1)) := by
    have := Nat.cast_div_le (α := ℝ) (m := L) (n := 2 * (d - 1))
    have hcast : ((2 * (d - 1) : ℕ) : ℝ) = 2 * ((d : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rwa [hcast] at this
  linarith

/-! ### Sums of steps -/

lemma sum_shift (f : ℕ → ℝ) (a : ℕ) :
    ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, f (j + a) = ∑ t ∈ Finset.Ico (1 + a) (1 + a + N), f t
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega), sum_shift f a N,
        show 1 + a + (N + 1) = (1 + a + N) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
      congr 2
      ring

lemma sum_tele (f : ℕ → ℝ) :
    ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, f j = ∑ j ∈ Finset.Icc 1 N, f (j + 1) + f 1 - f (N + 1)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), sum_tele f N]
      ring

/-! ### The bounds for `p = 2` -/

lemma sum2 (c : ℕ → Bool) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, |fP 2 (substr c j 2)| =
      N * (1 / 12) + (1 / 12) * ∑ t ∈ Finset.Ico 1 (1 + N), T c t := by
  simp only [win2, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    ← Finset.mul_sum]
  have := sum_shift (T c) 0 N
  simp only [add_zero] at this
  rw [this]
  push_cast
  ring

/-! ### The bounds for `p = 4` -/

lemma sum4 (c : ℕ → Bool) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, |fP 4 (substr c j 4)| =
      N * wA + (2 * (wB - wA) + (wC - wA)) * ∑ t ∈ Finset.Ico 2 (2 + N), T c t +
        (wB - wA) * (T c 1 - T c (N + 1) - T c 2 + T c (N + 2)) +
        (wD - 2 * wB + wA) * ∑ j ∈ Finset.Icc 1 N, Q c j := by
  simp only [win4, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h1 := sum_tele (T c) N
  have h2 := sum_tele (fun j => T c (j + 1)) N
  have h3 := sum_shift (T c) 1 N
  simp only [show (1 : ℕ) + 1 = 2 by rfl] at h3
  have e : ∀ j : ℕ, j + 1 + 1 = j + 2 := fun j => by ring
  simp only [e] at h2
  rw [h1]
  rw [show ∑ j ∈ Finset.Icc 1 N, T c (j + 2) = ∑ j ∈ Finset.Icc 1 N, T c (j + 1) - T c (1 + 1) + T c (N + 1 + 1)
    by linarith]
  rw [h3]
  push_cast
  simp only [show (1 : ℕ) + 1 = 2 by rfl, show N + 1 + 1 = N + 2 by ring]
  ring

lemma wABCD_bounds : 0 ≤ 2 * (wB - wA) + (wC - wA) ∧ 0 ≤ wD - 2 * wB + wA ∧ 0 ≤ wC ∧ 0 ≤ wD ∧
    |wB - wA| ≤ 1 := by
  have h1 := absX1
  have h2 := absX2
  have h3 := absX3
  have h4 := absX4
  unfold wA wB wC wD
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

lemma Q_wave (d : ℕ) (b : Bool) (hd : 3 ≤ d) (j : ℕ) : Q (wave d b) j = 0 := by
  unfold Q
  rw [if_neg]
  rintro ⟨h0, h1, h2, h3⟩
  have := wave_sep d b (by omega) j (j + 2) ⟨h0, h1⟩ ⟨h2, by rw [show j + 2 + 1 = j + 3 by ring]; exact h3⟩
    (by omega)
  omega

/-! ### `d = 2`: alternating patterns -/

lemma alt_of_RC2 (c : ℕ → Bool) (M : ℕ) (hrc : RC c M 2) (t : ℕ) (ht : 1 ≤ t) (htM : t + 1 ≤ M) :
    c (t + 1) = !c t := by
  by_contra hc
  have heq : c (t + 1) = c t := by
    cases h1 : c t <;> cases h2 : c (t + 1) <;> simp_all
  have := hrc t (t + 1) ht (by omega) htM (by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    rcases (show i = t ∨ i = t + 1 by omega) with rfl | rfl
    · rfl
    · exact heq)
  omega

lemma win4_alt (c : ℕ → Bool) (M : ℕ) (hrc : RC c M 2) (j : ℕ) (hj : 1 ≤ j) (hjM : j + 3 ≤ M) :
    |fP 4 (substr c j 4)| = if c j = true then wC else wD := by
  have a1 := alt_of_RC2 c M hrc j hj (by omega)
  have a2 := alt_of_RC2 c M hrc (j + 1) (by omega) (by omega)
  have a3 := alt_of_RC2 c M hrc (j + 2) (by omega) (by omega)
  rw [win4]
  unfold T Q
  rw [show j + 1 + 1 = j + 2 by ring] at a2
  rw [show j + 2 + 1 = j + 3 by ring] at a3
  rcases h : c j with _ | _ <;> simp_all <;> ring

lemma alt_sum (g : ℕ → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : ∀ j, g j = A ∨ g j = B)
    (N0 : ℕ) (hpair : ∀ j, 1 ≤ j → j + 1 ≤ N0 → g j + g (j + 1) = A + B) :
    ∀ N, N ≤ N0 → |∑ j ∈ Finset.Icc 1 N, g j - N * ((A + B) / 2)| ≤ (A + B) / 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    match N, ih, hN with
    | 0, _, _ => simp; linarith
    | 1, _, _ =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul]
      rw [abs_le]
      rcases hg 1 with h | h <;> rw [h] <;> constructor <;> linarith
    | N + 2, ih, hN =>
      have h1 := ih N (by omega) (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hp := hpair (N + 1) (by omega) (by omega)
      rw [show ∑ j ∈ Finset.Icc 1 N, g j + g (N + 1) + g (N + 1 + 1) - ((N + 2 : ℕ) : ℝ) * ((A + B) / 2) =
        ∑ j ∈ Finset.Icc 1 N, g j - (N : ℝ) * ((A + B) / 2) by push_cast; linarith]
      exact h1

/-! ### From window-sum bounds to the limits -/

open Filter Topology

lemma RC_of_longestRun (p N d : ℕ) (c' : Fin (N + p - 1) → Bool)
    (h : 1 + longestRun (N + p) (ofFin c') ≤ d) : RC (ofFin c') (N + p - 1) d := by
  intro j l hj hjl hlM hconst
  have hmem : (j, l) ∈ (Finset.Icc 1 (N + p - 1) ×ˢ Finset.Icc 1 (N + p - 1)).filter
      (fun jl => jl.1 ≤ jl.2 ∧ ∀ i ∈ Finset.Icc jl.1 jl.2, ofFin c' i = ofFin c' jl.1) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hj, by omega⟩, ⟨by omega, hlM⟩⟩, hjl, fun i hi => hconst i (Finset.mem_Icc.mpr hi)⟩
  have := Finset.le_sup (f := fun jl : ℕ × ℕ => jl.2 - jl.1 + 1) hmem
  unfold longestRun at h
  simp only at this
  omega

lemma ofFin_wave (p N d : ℕ) (b : Bool) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ N + p - 1) :
    ofFin (fun i : Fin (N + p - 1) => wave d b ((i : ℕ) + 1)) k = wave d b k := by
  unfold ofFin
  rw [dif_pos ⟨hk1, hk2⟩]
  simp only
  congr 1
  omega

lemma wave_constraint (p N d : ℕ) (b : Bool) (hd : 2 ≤ d) :
    1 + longestRun (N + p) (ofFin (fun i : Fin (N + p - 1) => wave d b ((i : ℕ) + 1))) ≤ d := by
  unfold longestRun
  have : ((Finset.Icc 1 (N + p - 1) ×ˢ Finset.Icc 1 (N + p - 1)).filter
      (fun jl => jl.1 ≤ jl.2 ∧ ∀ i ∈ Finset.Icc jl.1 jl.2,
        ofFin (fun i : Fin (N + p - 1) => wave d b ((i : ℕ) + 1)) i =
          ofFin (fun i : Fin (N + p - 1) => wave d b ((i : ℕ) + 1)) jl.1)).sup
      (fun jl => jl.2 - jl.1 + 1) ≤ d - 1 := by
    apply Finset.sup_le
    intro jl hjl
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hjl
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5, h6⟩ := hjl
    have hc : ∀ i ∈ Finset.Icc jl.1 jl.2, wave d b i = wave d b jl.1 := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have := h6 i hi'
      rw [ofFin_wave p N d b i (by omega) (by omega), ofFin_wave p N d b jl.1 h1 h2] at this
      exact this
    have := wave_RC d b hd (N + p - 1) jl.1 jl.2 h1 h5 h4 hc
    omega
  omega

lemma mean_wave (p N d : ℕ) (b : Bool) :
    meanAbsF p N (ofFin (fun i : Fin (N + p - 1) => wave d b ((i : ℕ) + 1))) =
      meanAbsF p N (wave d b) := by
  unfold meanAbsF
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Icc] at hj
  congr 2
  funext i
  unfold substr
  have := i.isLt
  exact ofFin_wave p N d b (j + i) (by omega) (by omega)

lemma limit_of_bounds (p d : ℕ) (hd : 2 ≤ d) (ℓ K : ℝ)
    (hlow : ∀ N : ℕ, 1 ≤ N → ∀ c : ℕ → Bool, RC c (N + p - 1) d →
      (N : ℝ) * ℓ - K ≤ ∑ j ∈ Finset.Icc 1 N, |fP p (substr c j p)|)
    (hup : ∀ (b : Bool) (N : ℕ), 1 ≤ N →
      ∑ j ∈ Finset.Icc 1 N, |fP p (substr (wave d b) j p)| ≤ (N : ℝ) * ℓ + K) :
    ∃ ℓ' : ℝ, Tendsto (fun N : ℕ => minMeanAbsFDepth p d N) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF p N (wave d true)) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF p N (wave d false)) atTop (𝓝 ℓ') := by
  have hmean : ∀ (N : ℕ) (c : ℕ → Bool), 1 ≤ N → (N : ℝ) * ℓ - K ≤ ∑ j ∈ Finset.Icc 1 N, |fP p (substr c j p)| →
      ℓ - K / N ≤ meanAbsF p N c := by
    intro N c hN h
    unfold meanAbsF
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
    linarith
  have hmean' : ∀ (N : ℕ) (c : ℕ → Bool), 1 ≤ N → ∑ j ∈ Finset.Icc 1 N, |fP p (substr c j p)| ≤ (N : ℝ) * ℓ + K →
      meanAbsF p N c ≤ ℓ + K / N := by
    intro N c hN h
    unfold meanAbsF
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
    linarith
  have hwav : ∀ (b : Bool) (N : ℕ), 1 ≤ N →
      ℓ - K / N ≤ meanAbsF p N (wave d b) ∧ meanAbsF p N (wave d b) ≤ ℓ + K / N := by
    intro b N hN
    exact ⟨hmean N _ hN (hlow N hN _ (wave_RC d b hd _)), hmean' N _ hN (hup b N hN)⟩
  have hmin : ∀ N : ℕ, 1 ≤ N →
      ℓ - K / N ≤ minMeanAbsFDepth p d N ∧ minMeanAbsFDepth p d N ≤ ℓ + K / N := by
    intro N hN
    have hmem : meanAbsF p N (ofFin (fun i : Fin (N + p - 1) => wave d true ((i : ℕ) + 1))) ∈
        {m : ℝ | ∃ c : Fin (N + p - 1) → Bool,
          1 + longestRun (N + p) (ofFin c) ≤ d ∧ m = meanAbsF p N (ofFin c)} :=
      ⟨_, wave_constraint p N d true hd, rfl⟩
    have hlb : ∀ m ∈ {m : ℝ | ∃ c : Fin (N + p - 1) → Bool,
        1 + longestRun (N + p) (ofFin c) ≤ d ∧ m = meanAbsF p N (ofFin c)}, ℓ - K / N ≤ m := by
      rintro m ⟨c, hc, rfl⟩
      exact hmean N _ hN (hlow N hN _ (RC_of_longestRun p N d c hc))
    unfold minMeanAbsFDepth
    refine ⟨le_csInf ⟨_, hmem⟩ hlb, ?_⟩
    refine (csInf_le ⟨ℓ - K / N, hlb⟩ hmem).trans ?_
    rw [mean_wave]
    exact (hwav true N hN).2
  have hlo : Tendsto (fun N : ℕ => ℓ - K / N) atTop (𝓝 ℓ) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  have hhi : Tendsto (fun N : ℕ => ℓ + K / N) atTop (𝓝 ℓ) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat K)
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (eventually_atTop.mpr ⟨1, fun N hN => (hmin N hN).1⟩)
      (eventually_atTop.mpr ⟨1, fun N hN => (hmin N hN).2⟩)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (eventually_atTop.mpr ⟨1, fun N hN => (hwav true N hN).1⟩)
      (eventually_atTop.mpr ⟨1, fun N hN => (hwav true N hN).2⟩)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (eventually_atTop.mpr ⟨1, fun N hN => (hwav false N hN).1⟩)
      (eventually_atTop.mpr ⟨1, fun N hN => (hwav false N hN).2⟩)

/-! ### The three cases -/

lemma case2 (d : ℕ) (hd : 2 ≤ d) :
    ∃ ℓ' : ℝ, Tendsto (fun N : ℕ => minMeanAbsFDepth 2 d N) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF 2 N (wave d true)) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF 2 N (wave d false)) atTop (𝓝 ℓ') := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by linarith
  apply limit_of_bounds 2 d hd (1 / 12 + (1 / 12) / (2 * ((d : ℝ) - 1))) (1 / 12)
  · intro N hN c hrc
    rw [sum2]
    have := count_lower c (N + 2 - 1) d hd hrc 1 N le_rfl (by omega)
    have e : (N : ℝ) * (1 / 12 + 1 / 12 / (2 * ((d : ℝ) - 1))) - 1 / 12 =
        N * (1 / 12) + (1 / 12) * ((N : ℝ) / (2 * ((d : ℝ) - 1)) - 1) := by
      field_simp; ring
    rw [e]
    linarith
  · intro b N hN
    rw [sum2]
    have := wave_count d b hd 1 N
    have e : (N : ℝ) * (1 / 12 + 1 / 12 / (2 * ((d : ℝ) - 1))) + 1 / 12 =
        N * (1 / 12) + (1 / 12) * ((N : ℝ) / (2 * ((d : ℝ) - 1)) + 1) := by
      field_simp; ring
    rw [e]
    linarith

lemma case4 (d : ℕ) (hd : 3 ≤ d) :
    ∃ ℓ' : ℝ, Tendsto (fun N : ℕ => minMeanAbsFDepth 4 d N) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF 4 N (wave d true)) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF 4 N (wave d false)) atTop (𝓝 ℓ') := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by linarith
  obtain ⟨hE, hδ, -, -, hBA⟩ := wABCD_bounds
  set E := 2 * (wB - wA) + (wC - wA) with hEdef
  have hX : ∀ c : ℕ → Bool, ∀ N : ℕ,
      |(wB - wA) * (T c 1 - T c (N + 1) - T c 2 + T c (N + 2))| ≤ 2 := by
    intro c N
    rw [abs_mul]
    have h1 : |T c 1 - T c (N + 1) - T c 2 + T c (N + 2)| ≤ 2 := by
      rw [abs_le]
      have := T_nonneg c 1; have := T_nonneg c (N + 1); have := T_nonneg c 2
      have := T_nonneg c (N + 2); have := T_le_one c 1; have := T_le_one c (N + 1)
      have := T_le_one c 2; have := T_le_one c (N + 2)
      constructor <;> linarith
    calc |wB - wA| * |T c 1 - T c (N + 1) - T c 2 + T c (N + 2)| ≤ 1 * 2 :=
          mul_le_mul hBA h1 (abs_nonneg _) zero_le_one
      _ = 2 := by ring
  apply limit_of_bounds 4 d (by omega) (wA + E / (2 * ((d : ℝ) - 1))) (E + 2)
  · intro N hN c hrc
    rw [sum4]
    have hS := count_lower c (N + 4 - 1) d (by omega) hrc 2 N (by norm_num) (by omega)
    have hQ : 0 ≤ ∑ j ∈ Finset.Icc 1 N, Q c j := Finset.sum_nonneg (fun j _ => Q_nonneg c j)
    have h1 := (abs_le.mp (hX c N)).1
    have h2 : E * ((N : ℝ) / (2 * ((d : ℝ) - 1)) - 1) ≤ E * ∑ t ∈ Finset.Ico 2 (2 + N), T c t :=
      mul_le_mul_of_nonneg_left hS hE
    have h3 : 0 ≤ (wD - 2 * wB + wA) * ∑ j ∈ Finset.Icc 1 N, Q c j := mul_nonneg hδ hQ
    have e : (N : ℝ) * (wA + E / (2 * ((d : ℝ) - 1))) - (E + 2) =
        N * wA + E * ((N : ℝ) / (2 * ((d : ℝ) - 1)) - 1) - 2 := by
      field_simp; ring
    rw [e]
    linarith
  · intro b N hN
    rw [sum4]
    have hS := wave_count d b (by omega) 2 N
    have hQ : ∑ j ∈ Finset.Icc 1 N, Q (wave d b) j = 0 :=
      Finset.sum_eq_zero (fun j _ => Q_wave d b hd j)
    have h1 := (abs_le.mp (hX (wave d b) N)).2
    have h2 : E * ∑ t ∈ Finset.Ico 2 (2 + N), T (wave d b) t ≤ E * ((N : ℝ) / (2 * ((d : ℝ) - 1)) + 1) :=
      mul_le_mul_of_nonneg_left hS hE
    have e : (N : ℝ) * (wA + E / (2 * ((d : ℝ) - 1))) + (E + 2) =
        N * wA + E * ((N : ℝ) / (2 * ((d : ℝ) - 1)) + 1) + 2 := by
      field_simp; ring
    rw [e, hQ, mul_zero, add_zero]
    linarith

lemma case4_two :
    ∃ ℓ' : ℝ, Tendsto (fun N : ℕ => minMeanAbsFDepth 4 2 N) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF 4 N (wave 2 true)) atTop (𝓝 ℓ') ∧
      Tendsto (fun N : ℕ => meanAbsF 4 N (wave 2 false)) atTop (𝓝 ℓ') := by
  obtain ⟨-, -, hC, hD, -⟩ := wABCD_bounds
  have key : ∀ N : ℕ, ∀ c : ℕ → Bool, RC c (N + 4 - 1) 2 →
      |∑ j ∈ Finset.Icc 1 N, |fP 4 (substr c j 4)| - N * ((wC + wD) / 2)| ≤ (wC + wD) / 2 := by
    intro N c hrc
    have hs : ∑ j ∈ Finset.Icc 1 N, |fP 4 (substr c j 4)| =
        ∑ j ∈ Finset.Icc 1 N, (if c j = true then wC else wD) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Icc] at hj
      exact win4_alt c (N + 4 - 1) hrc j hj.1 (by omega)
    rw [hs]
    apply alt_sum (fun j => if c j = true then wC else wD) wC wD hC hD
      (fun j => by by_cases h : c j = true <;> simp [h]) (N + 2) _ N (by omega)
    intro j hj1 hj2
    have := alt_of_RC2 c (N + 4 - 1) hrc j hj1 (by omega)
    simp only [this]
    cases c j <;> simp; ring
  apply limit_of_bounds 4 2 le_rfl ((wC + wD) / 2) ((wC + wD) / 2)
  · intro N _ c hrc
    have := (abs_le.mp (key N c hrc)).1
    linarith
  · intro b N _
    have := (abs_le.mp (key N (wave 2 b) (wave_RC 2 b le_rfl _))).2
    linarith

end F5Aux

open Filter Topology F5Aux in
/-- Fact 5 (arXiv:2610.03672v1, Appendix A, p. 24). -/
theorem solution (p : ℕ) (hp : p = 2 ∨ p = 4) (d : ℕ) (hd : 2 ≤ d) :
    ∃ ℓ : ℝ, Tendsto (fun N : ℕ => minMeanAbsFDepth p d N) atTop (𝓝 ℓ) ∧
      Tendsto (fun N : ℕ => meanAbsF p N (wave d true)) atTop (𝓝 ℓ) ∧
      Tendsto (fun N : ℕ => meanAbsF p N (wave d false)) atTop (𝓝 ℓ) := by
  rcases hp with rfl | rfl
  · exact case2 d hd
  · rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
    · exact case4_two
    · exact case4 d hd3
