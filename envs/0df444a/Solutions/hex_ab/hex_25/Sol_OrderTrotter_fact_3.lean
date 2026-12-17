-- Prove2me | solution 1 for OrderTrotter.fact_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:23:25.961835+00:00
-- url     : https://prove2.me/submissions/cbebd603-16a6-4bb4-87d2-f085fc46ab64

import Mathlib
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient

set_option autoImplicit false

open OrderTrotter
namespace F3Aux

structure Q3 where
  a : ℚ
  b : ℚ
  c : ℚ
deriving DecidableEq

def Q3.add (x y : Q3) : Q3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def Q3.mul (x y : Q3) : Q3 :=
  ⟨x.a * y.a + 4 * (x.b * y.c + x.c * y.b), x.a * y.b + x.b * y.a + 4 * (x.c * y.c),
    x.a * y.c + x.b * y.b + x.c * y.a⟩
def q0 : Q3 := ⟨0, 0, 0⟩
def q1 : Q3 := ⟨1, 0, 0⟩
def muq : Q3 := ⟨4/15, 1/15, 1/60⟩
def nuq : Q3 := ⟨-1/15, -4/15, -1/15⟩
def halfq : Q3 := ⟨1/2, 0, 0⟩

def s2q (s : List ℕ) : List (ℕ × Q3) :=
  s.map (fun j => (j, halfq)) ++ s.reverse.map (fun j => (j, halfq))
def scq (c : Q3) (L : List (ℕ × Q3)) : List (ℕ × Q3) := L.map (fun g => (g.1, Q3.mul c g.2))
def s4q (s : List ℕ) : List (ℕ × Q3) :=
  scq muq (s2q s) ++ scq muq (s2q s) ++ scq nuq (s2q s) ++ scq muq (s2q s) ++ scq muq (s2q s)

def qget (l : List Q3) (n : ℕ) : Q3 := l.getD n q0
def qstep (l : List Q3) (g : ℕ × Q3) : List Q3 :=
  if 1 ≤ g.1 ∧ g.1 ≤ 5 then l.set g.1 (Q3.add (qget l g.1) (Q3.mul g.2 (qget l (g.1 - 1))))
  else l
def e0q : List Q3 := [q1, q0, q0, q0, q0, q0]
def qfinal (c' : Fin 4 → Bool) : Q3 :=
  qget ((s4q (seqOfPattern (ofFin c') 4)).foldl qstep e0q) 5

def V1 : Q3 := ⟨1801/225000, -313/1800000, -29/225000⟩
def V2 : Q3 := ⟨1199/150000, -109/900000, 49/900000⟩
def V3 : Q3 := ⟨272/28125, 59/100000, 67/450000⟩
def V4 : Q3 := ⟨713/112500, -211/225000, -61/150000⟩


/-! ## Evaluation in `ℝ` -/

noncomputable def tt : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (((4 : ℕ) : ℝ) - 1))

lemma tt_cube : tt ^ 3 = 4 := by
  unfold tt
  rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

lemma tt_nonneg : 0 ≤ tt := by unfold tt; positivity

noncomputable def Q3.ev (x : Q3) : ℝ := (x.a : ℝ) + (x.b : ℝ) * tt + (x.c : ℝ) * tt ^ 2

lemma ev_add (x y : Q3) : (Q3.add x y).ev = x.ev + y.ev := by
  simp only [Q3.add, Q3.ev]; push_cast; ring

lemma ev_mul (x y : Q3) : (Q3.mul x y).ev = x.ev * y.ev := by
  simp only [Q3.mul, Q3.ev]; push_cast
  have h := tt_cube
  linear_combination (-((x.b : ℝ) * y.c + (x.c : ℝ) * y.b + (x.c : ℝ) * y.c * tt)) * h

lemma ev_muq : muq.ev = suzukiMu 4 := by
  have h := tt_cube
  unfold suzukiMu
  rw [show (4 : ℝ) ^ ((1 : ℝ) / (((4 : ℕ) : ℝ) - 1)) = tt from rfl]
  apply eq_inv_of_mul_eq_one_right
  simp only [muq, Q3.ev]; push_cast
  linear_combination (-(1 : ℝ) / 60) * h

lemma ev_nuq : nuq.ev = 1 - 4 * suzukiMu 4 := by
  rw [← ev_muq]; simp only [nuq, muq, Q3.ev]; push_cast; ring

lemma ev_halfq : halfq.ev = 1 / 2 := by simp [halfq, Q3.ev]

noncomputable def evg (g : ℕ × Q3) : ℕ × ℝ := (g.1, g.2.ev)

lemma s4q_map (s : List ℕ) : (s4q s).map evg = suzukiList 4 s := by
  simp [s4q, scq, s2q, suzukiList, suzukiListAux, scaleList, suzuki2List, List.map_append,
    List.map_map, Function.comp_def, evg, ev_mul, ev_muq, ev_nuq, ev_halfq]

/-! ## Path-matrix gates -/

lemma exp_nil {k : ℕ} (x : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) (hx : x ^ m = 0) :
    NormedSpace.exp x = ∑ n ∈ Finset.range m, ((n.factorial : ℝ)⁻¹) • x ^ n := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) x]
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  rw [show n = m + (n - m) by omega, pow_add, hx, zero_mul, smul_zero]

lemma pm_sq (j : ℕ) : pathMat 4 j * pathMat 4 j = 0 := by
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
  · rw [smul_pow, pow_two (pathMat 4 j), pm_sq, smul_zero]

noncomputable def rstep (v : Fin (4 + 2) → ℝ) (g : ℕ × ℝ) : Fin (4 + 2) → ℝ :=
  Matrix.vecMul v (NormedSpace.exp (g.2 • pathMat 4 g.1))

lemma vecMul_prod (L : List (ℕ × ℝ)) (v : Fin (4 + 2) → ℝ) :
    Matrix.vecMul v (L.map (fun g => NormedSpace.exp (g.2 • pathMat 4 g.1))).prod =
      L.foldl rstep v := by
  induction L generalizing v with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← Matrix.vecMul_vecMul, ih]
    rfl

noncomputable def vget (v : Fin (4 + 2) → ℝ) (n : ℕ) : ℝ := if h : n < 6 then v ⟨n, h⟩ else 0

lemma vecMul_path (v : Fin (4 + 2) → ℝ) (j : ℕ) (k : Fin (4 + 2)) :
    Matrix.vecMul v (pathMat 4 j) k = if 1 ≤ j ∧ j ≤ 5 ∧ k.val = j then vget v (j - 1) else 0 := by
  unfold pathMat
  by_cases h : 1 ≤ j ∧ j ≤ 4 + 1
  · rw [dif_pos h]
    have hv : vget v (j - 1) = v ⟨j - 1, by omega⟩ := by unfold vget; rw [dif_pos (by omega)]
    rw [hv]
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · rw [Matrix.single_apply]
      by_cases hk : k.val = j
      · have e : (⟨j, by omega⟩ : Fin (4 + 2)) = k := Fin.ext hk.symm
        rw [if_pos ⟨rfl, e⟩, if_pos (show 1 ≤ j ∧ j ≤ 5 ∧ k.val = j from ⟨h.1, by omega, hk⟩),
          mul_one]
      · have e : ¬ ((⟨j, by omega⟩ : Fin (4 + 2)) = k) := fun h' => hk (by rw [← h'])
        rw [if_neg (fun h' => e h'.2),
          if_neg (show ¬ (1 ≤ j ∧ j ≤ 5 ∧ k.val = j) from fun h' => hk h'.2.2), mul_zero]
    · intro b _ hb
      rw [Matrix.single_apply, if_neg (fun h' => hb h'.1.symm), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [dif_neg h, if_neg (show ¬ (1 ≤ j ∧ j ≤ 5 ∧ k.val = j) from fun h' => h ⟨h'.1, by omega⟩)]
    simp

lemma rstep_apply (v : Fin (4 + 2) → ℝ) (j : ℕ) (c : ℝ) (k : Fin (4 + 2)) :
    rstep v (j, c) k = v k + (if 1 ≤ j ∧ j ≤ 5 ∧ k.val = j then c * vget v (j - 1) else 0) := by
  unfold rstep
  simp only [exp_gate, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, vecMul_path]
  split_ifs <;> ring

/-! ## The rational propagation computes the real one -/

noncomputable def toVec (l : List Q3) : Fin (4 + 2) → ℝ := fun k => (qget l k.val).ev

lemma qget_set (l : List Q3) (j : ℕ) (x : Q3) (hj : j < l.length) (n : ℕ) :
    qget (l.set j x) n = if n = j then x else qget l n := by
  unfold qget
  by_cases hn : n = j
  · subst hn; simp [List.getD_eq_getElem?_getD, hj]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, hn, Ne.symm hn]

lemma qstep_length (l : List Q3) (g : ℕ × Q3) : (qstep l g).length = l.length := by
  unfold qstep; split_ifs <;> simp

lemma toVec_step (l : List Q3) (hl : l.length = 6) (g : ℕ × Q3) :
    toVec (qstep l g) = rstep (toVec l) (evg g) := by
  funext k
  obtain ⟨j, c⟩ := g
  simp only [evg]
  rw [rstep_apply]
  simp only [toVec, qstep]
  by_cases h : 1 ≤ j ∧ j ≤ 5
  · rw [if_pos h, qget_set _ _ _ (by omega)]
    by_cases hk : k.val = j
    · rw [if_pos hk, if_pos ⟨h.1, h.2, hk⟩, ev_add, ev_mul, hk]
      have hv : vget (toVec l) (j - 1) = (qget l (j - 1)).ev := by
        unfold vget; rw [dif_pos (by omega)]; rfl
      rw [hv]
    · rw [if_neg hk, if_neg (by omega), add_zero]
  · rw [if_neg h, if_neg (by omega), add_zero]

lemma toVec_foldl (L : List (ℕ × Q3)) (l : List Q3) (hl : l.length = 6) :
    toVec (L.foldl qstep l) = (L.map evg).foldl rstep (toVec l) := by
  induction L generalizing l with
  | nil => rfl
  | cons g L ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih _ (by rw [qstep_length, hl]), toVec_step l hl]

lemma toVec_e0q : toVec e0q = fun k => if k.val = 0 then 1 else 0 := by
  funext k
  fin_cases k <;> simp [toVec, e0q, qget, q0, q1, Q3.ev]

lemma entry_eq (M : Matrix (Fin (4 + 2)) (Fin (4 + 2)) ℝ) (j : Fin (4 + 2)) :
    M 0 j = Matrix.vecMul (toVec e0q) M j := by
  rw [toVec_e0q]
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## The exact exponential -/

noncomputable def Nsh : Matrix (Fin (4 + 2)) (Fin (4 + 2)) ℝ :=
  Matrix.of fun a b => if b.val = a.val + 1 then 1 else 0

lemma sum_path : (∑ i ∈ Finset.Icc 1 (4 + 1), pathMat 4 i) = Nsh := by
  have hI : Finset.Icc 1 (4 + 1) = {1, 2, 3, 4, 5} := by decide
  rw [hI]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Nsh, pathMat, Finset.sum_insert, Matrix.add_apply, Matrix.single_apply]

lemma Nsh_pow (k : ℕ) (a b : Fin (4 + 2)) :
    (Nsh ^ k) a b = if b.val = a.val + k then 1 else 0 := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : a = b
    · subst h; simp
    · have : b.val ≠ a.val := fun h' => h (Fin.ext h'.symm)
      simp [h, this]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hb : b.val = 0
    · rw [Finset.sum_eq_zero]
      · rw [if_neg (by omega)]
      · intro l _
        simp [Nsh, hb]
    · rw [Finset.sum_eq_single ⟨b.val - 1, by omega⟩]
      · rw [ih]
        have e1 : Nsh ⟨b.val - 1, by omega⟩ b = 1 := by
          simp only [Nsh, Matrix.of_apply]; rw [if_pos (by simp; omega)]
        rw [e1, mul_one]
        simp only [Fin.val_mk]
        by_cases h : b.val = a.val + (k + 1)
        · rw [if_pos (show b.val - 1 = a.val + k by omega), if_pos h]
        · rw [if_neg (show ¬ (b.val - 1 = a.val + k) by omega), if_neg h]
      · intro l _ hl
        have : ¬ (b.val = l.val + 1) := by
          intro h'; apply hl; ext; simp; omega
        simp [Nsh, this]
      · intro h; exact absurd (Finset.mem_univ _) h

lemma expN_entry : NormedSpace.exp (∑ i ∈ Finset.Icc 1 (4 + 1), pathMat 4 i) 0
    (Fin.last (4 + 1)) = 1 / 120 := by
  rw [sum_path]
  have h6 : Nsh ^ 6 = 0 := by
    ext a b
    rw [Nsh_pow]
    simp only [Matrix.zero_apply]
    rw [if_neg (by omega)]
  rw [exp_nil Nsh 6 h6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Matrix.add_apply, Matrix.smul_apply,
    Nsh_pow, smul_eq_mul]
  simp [Nat.factorial]

lemma fP4_val (c' : Fin 4 → Bool) : fP 4 c' = (qfinal c').ev - 1 / 120 := by
  unfold fP
  rw [expN_entry]
  congr 1
  rw [← s4q_map]
  rw [entry_eq (((s4q (seqOfPattern (ofFin c') 4)).map evg).map
    (fun g => NormedSpace.exp (g.2 • pathMat 4 g.1))).prod (Fin.last (4 + 1)), vecMul_prod,
    ← toVec_foldl _ _ rfl]
  rfl

/-! ## Numerical bounds -/

lemma tt_lo : (1587401051968 / 1000000000000 : ℝ) ≤ tt := by
  by_contra h
  push_neg at h
  have h3 : tt ^ 3 < (1587401051968 / 1000000000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h tt_nonneg (by norm_num)
  rw [tt_cube] at h3
  norm_num at h3

lemma tt_hi : tt ≤ (1587401051969 / 1000000000000 : ℝ) := by
  by_contra h
  push_neg at h
  have h3 : (1587401051969 / 1000000000000 : ℝ) ^ 3 < tt ^ 3 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [tt_cube] at h3
  norm_num at h3

lemma tt_sq_lo : (1587401051968 / 1000000000000 : ℝ) ^ 2 ≤ tt ^ 2 :=
  pow_le_pow_left₀ (by norm_num) tt_lo 2

lemma tt_sq_hi : tt ^ 2 ≤ (1587401051969 / 1000000000000 : ℝ) ^ 2 :=
  pow_le_pow_left₀ tt_nonneg tt_hi 2

lemma val1 : |V1.ev - 1 / 120 - (-0.0009297)| ≤ 5e-8 := by
  have h1 := tt_lo; have h2 := tt_hi; have h3 := tt_sq_lo; have h4 := tt_sq_hi
  simp only [V1, Q3.ev]; push_cast
  rw [abs_le]; constructor <;> linarith

lemma val2 : |V2.ev - 1 / 120 - (-0.0003951)| ≤ 5e-8 := by
  have h1 := tt_lo; have h2 := tt_hi; have h3 := tt_sq_lo; have h4 := tt_sq_hi
  simp only [V2, Q3.ev]; push_cast
  rw [abs_le]; constructor <;> linarith

lemma val3 : |V3.ev - 1 / 120 - 0.002650| ≤ 5e-7 := by
  have h1 := tt_lo; have h2 := tt_hi; have h3 := tt_sq_lo; have h4 := tt_sq_hi
  simp only [V3, Q3.ev]; push_cast
  rw [abs_le]; constructor <;> linarith

lemma val4 : |V4.ev - 1 / 120 - (-0.004509)| ≤ 5e-7 := by
  have h1 := tt_lo; have h2 := tt_hi; have h3 := tt_sq_lo; have h4 := tt_sq_hi
  simp only [V4, Q3.ev]; push_cast
  rw [abs_le]; constructor <;> linarith

/-! ## The four classes (exact computation) -/

lemma class1 (a b c d : Bool) :
    (¬ (![a, b, c, d] 0 = false ∧ ![a, b, c, d] 1 = true) ∧
      ¬ (![a, b, c, d] 1 = false ∧ ![a, b, c, d] 2 = true) ∧
      ¬ (![a, b, c, d] 2 = false ∧ ![a, b, c, d] 3 = true)) → qfinal ![a, b, c, d] = V1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

lemma class2 (a b c d : Bool) :
    ((![a, b, c, d] 0 = false ∧ ![a, b, c, d] 1 = true) ∧
        ¬ (![a, b, c, d] 2 = false ∧ ![a, b, c, d] 3 = true) ∨
      ¬ (![a, b, c, d] 0 = false ∧ ![a, b, c, d] 1 = true) ∧
        (![a, b, c, d] 2 = false ∧ ![a, b, c, d] 3 = true)) → qfinal ![a, b, c, d] = V2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

lemma class3 (a b c d : Bool) :
    (![a, b, c, d] 1 = false ∧ ![a, b, c, d] 2 = true) → qfinal ![a, b, c, d] = V3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

lemma class4 : qfinal ![false, true, false, true] = V4 := by decide +kernel

end F3Aux

open F3Aux in
/-- Fact 3 (with Fact 2) (arXiv:2610.03672v1, Appendix A, p. 24). For `c' = c'_1c'_2c'_3c'_4 ∈
{0,1}^4` (`false` = 0, `true` = 1), `f_4(c')` is, to the printed 4 significant digits (within half
a unit in the last printed digit):
`−0.0009297` if `c'` contains no `01` substring;
`−0.0003951` if exactly one of `c'_1c'_2`, `c'_3c'_4` is `01`;
`0.002650` if `c'_2c'_3 = 01`;
`−0.004509` if `c' = 0101`.
These cases are exhaustive, so `f_4` takes only these four values (Fact 2). -/
theorem solution (c' : Fin 4 → Bool) :
    ((¬ (c' 0 = false ∧ c' 1 = true) ∧ ¬ (c' 1 = false ∧ c' 2 = true) ∧
        ¬ (c' 2 = false ∧ c' 3 = true)) →
      |fP 4 c' - (-0.0009297)| ≤ 5e-8) ∧
    (((c' 0 = false ∧ c' 1 = true) ∧ ¬ (c' 2 = false ∧ c' 3 = true) ∨
        ¬ (c' 0 = false ∧ c' 1 = true) ∧ (c' 2 = false ∧ c' 3 = true)) →
      |fP 4 c' - (-0.0003951)| ≤ 5e-8) ∧
    ((c' 1 = false ∧ c' 2 = true) → |fP 4 c' - 0.002650| ≤ 5e-7) ∧
    (c' = ![false, true, false, true] → |fP 4 c' - (-0.004509)| ≤ 5e-7) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Bool, c' = ![a, b, c, d] :=
    ⟨c' 0, c' 1, c' 2, c' 3, by ext i; fin_cases i <;> rfl⟩
  simp only [fP4_val]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [class1 a b c d h]; exact val1
  · rw [class2 a b c d h]; exact val2
  · rw [class3 a b c d h]; exact val3
  · rw [h, class4]; exact val4
