-- Prove2me | solution 1 for RightEntanglement.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:21:12.190896+00:00
-- url     : https://prove2.me/submissions/92098910-54a3-4515-9137-9f9df48c66a4

import Mathlib
import Definitions.hex_b0.hex_02.Def_RightEntanglement_FMS

open RightEntanglement Matrix
open scoped Kronecker ComplexOrder

namespace P1

lemma prod3 {R : Type*} [Ring R] [Algebra ℂ R] (O0 O1 O2 : R) (ε s0 s1 s2 : ℂ)
    (h01 : O0 * O1 = ε • O2) (h02 : O0 * O2 = ε • O1) (h12 : O1 * O2 = ε • O0) (h22 : O2 * O2 = 1)
    (hs0 : s0 * s0 = 1) (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1) (hε : s0 * s1 * s2 = ε) :
    ((1 / 2 : ℂ) • (1 + s0 • O0)) * ((1 / 2 : ℂ) • (1 + s1 • O1)) * ((1 / 2 : ℂ) • (1 + s2 • O2)) =
      (1 / 4 : ℂ) • (1 + s0 • O0 + s1 • O1 + s2 • O2) := by
  have hεε : ε * ε = 1 := by
    rw [← hε]
    linear_combination (s1 * s1 * s2 * s2) * hs0 + (s2 * s2) * hs1 + hs2
  have e2 : s0 * s1 * ε = s2 := by
    rw [← hε]; linear_combination (s1 * s1 * s2) * hs0 + s2 * hs1
  have e1 : s0 * s2 * ε = s1 := by
    rw [← hε]; linear_combination (s1 * s2 * s2) * hs0 + s1 * hs2
  have e0 : s1 * s2 * ε = s0 := by
    rw [← hε]; linear_combination (s0 * s2 * s2) * hs1 + s0 * hs2
  have e3 : s0 * s1 * s2 * ε = 1 := by rw [hε, hεε]
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, h01, h02, h12, h22, smul_smul]
  linear_combination (norm := module) e3 • ((1 / 8 : ℂ) • (1 : R)) + e0 • ((1 / 8 : ℂ) • O0) +
    e1 • ((1 / 8 : ℂ) • O1) + e2 • ((1 / 8 : ℂ) • O2)

lemma signC_sq (u : ℤˣ) : signC u * signC u = 1 := by
  unfold signC
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp


/-! ### Integer models of the Mermin–Peres observables -/

def PX : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def PZ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
def PY' : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- Integer versions of the observables (all of them are real). -/
def OZ : Fin 3 → Fin 3 → Matrix Q2 Q2 ℤ :=
  ![![PZ ⊗ₖ 1, 1 ⊗ₖ PZ, PZ ⊗ₖ PZ],
    ![1 ⊗ₖ PX, PX ⊗ₖ 1, PX ⊗ₖ PX],
    ![PZ ⊗ₖ PX, PX ⊗ₖ PZ, -(PY' ⊗ₖ PY')]]

lemma msObs_eq (i j : Fin 3) : msObs i j = (OZ i j).map (Int.castRingHom ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [msObs, OZ, pauliX, pauliY, pauliZ, PX, PZ, PY', kroneckerMap_apply, Matrix.one_apply]

lemma OZ_row (i : Fin 3) :
    OZ i 0 * OZ i 1 = OZ i 2 ∧ OZ i 0 * OZ i 2 = OZ i 1 ∧ OZ i 1 * OZ i 2 = OZ i 0 ∧
      OZ i 2 * OZ i 2 = 1 := by
  fin_cases i <;> decide

lemma OZ_col01 (j : Fin 3) (hj : j ≠ 2) :
    OZ 0 j * OZ 1 j = OZ 2 j ∧ OZ 0 j * OZ 2 j = OZ 1 j ∧ OZ 1 j * OZ 2 j = OZ 0 j ∧
      OZ 2 j * OZ 2 j = 1 := by
  fin_cases j
  · decide
  · decide
  · exact absurd rfl hj

lemma OZ_col2 :
    OZ 0 2 * OZ 1 2 = -OZ 2 2 ∧ OZ 0 2 * OZ 2 2 = -OZ 1 2 ∧ OZ 1 2 * OZ 2 2 = -OZ 0 2 ∧
      OZ 2 2 * OZ 2 2 = 1 := by
  decide

local notation "φ" => Int.castRingHom ℂ

lemma map_mul' (A B : Matrix Q2 Q2 ℤ) : (A * B).map φ = A.map φ * B.map φ :=
  Matrix.map_mul

lemma row_rel (i : Fin 3) :
    msObs i 0 * msObs i 1 = msObs i 2 ∧ msObs i 0 * msObs i 2 = msObs i 1 ∧
      msObs i 1 * msObs i 2 = msObs i 0 ∧ msObs i 2 * msObs i 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := OZ_row i
  simp only [msObs_eq]
  refine ⟨by rw [← map_mul', h1], by rw [← map_mul', h2], by rw [← map_mul', h3],
    by rw [← map_mul', h4]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩

lemma col_rel01 (j : Fin 3) (hj : j ≠ 2) :
    msObs 0 j * msObs 1 j = msObs 2 j ∧ msObs 0 j * msObs 2 j = msObs 1 j ∧
      msObs 1 j * msObs 2 j = msObs 0 j ∧ msObs 2 j * msObs 2 j = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := OZ_col01 j hj
  simp only [msObs_eq]
  refine ⟨by rw [← map_mul', h1], by rw [← map_mul', h2], by rw [← map_mul', h3],
    by rw [← map_mul', h4]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩

lemma col_rel2 :
    msObs 0 2 * msObs 1 2 = -msObs 2 2 ∧ msObs 0 2 * msObs 2 2 = -msObs 1 2 ∧
      msObs 1 2 * msObs 2 2 = -msObs 0 2 ∧ msObs 2 2 * msObs 2 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := OZ_col2
  simp only [msObs_eq]
  refine ⟨by rw [← map_mul', h1, Matrix.map_neg _ (map_neg _)],
    by rw [← map_mul', h2, Matrix.map_neg _ (map_neg _)],
    by rw [← map_mul', h3, Matrix.map_neg _ (map_neg _)],
    by rw [← map_mul', h4]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩

lemma signC_mul (u v : ℤˣ) : signC (u * v) = signC u * signC v := by
  unfold signC; push_cast; ring

lemma rowProj_lin (i : Fin 3) (s : Fin 3 → ℤˣ) (hs : s 0 * s 1 * s 2 = 1) :
    rowProj i s = (1 / 4 : ℂ) • (1 + signC (s 0) • msObs i 0 + signC (s 1) • msObs i 1 +
      signC (s 2) • msObs i 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := row_rel i
  unfold rowProj
  refine prod3 _ _ _ 1 _ _ _ (by rw [one_smul, h1]) (by rw [one_smul, h2]) (by rw [one_smul, h3])
    h4 (signC_sq _) (signC_sq _) (signC_sq _) ?_
  rw [← signC_mul, ← signC_mul, hs]; simp [signC]

lemma colProj_lin (j : Fin 3) (t : Fin 3 → ℤˣ) (ht : t 0 * t 1 * t 2 = colParity j) :
    colProj j t = (1 / 4 : ℂ) • (1 + signC (t 0) • msObs 0 j + signC (t 1) • msObs 1 j +
      signC (t 2) • msObs 2 j) := by
  unfold colProj
  by_cases hj : j = 2
  · subst hj
    obtain ⟨h1, h2, h3, h4⟩ := col_rel2
    refine prod3 _ _ _ (-1) _ _ _ (by rw [neg_one_smul, h1]) (by rw [neg_one_smul, h2])
      (by rw [neg_one_smul, h3]) h4 (signC_sq _) (signC_sq _) (signC_sq _) ?_
    rw [← signC_mul, ← signC_mul, ht]; simp [colParity, signC]
  · obtain ⟨h1, h2, h3, h4⟩ := col_rel01 j hj
    refine prod3 _ _ _ 1 _ _ _ (by rw [one_smul, h1]) (by rw [one_smul, h2]) (by rw [one_smul, h3])
      h4 (signC_sq _) (signC_sq _) (signC_sq _) ?_
    rw [← signC_mul, ← signC_mul, ht]; simp [colParity, hj, signC]



/-- Integer eigenvectors of the rows. -/
def rwZ : Fin 3 → Fin 4 → Q2 → ℤ := fun i t u =>
  (![![![![1,0],![0,0]], ![![0,1],![0,0]], ![![0,0],![1,0]], ![![0,0],![0,1]]],
     ![![![1,1],![1,1]], ![![1,1],![-1,-1]], ![![1,-1],![1,-1]], ![![1,-1],![-1,1]]],
     ![![![1,1],![1,-1]], ![![1,1],![-1,1]], ![![1,-1],![1,1]], ![![1,-1],![-1,-1]]]] :
    Fin 3 → Fin 4 → Fin 2 → Fin 2 → ℤ) i t u.1 u.2

/-- Integer eigenvectors of the columns. -/
def cwZ : Fin 3 → Fin 4 → Q2 → ℤ := fun j t u =>
  (![![![![1,1],![0,0]], ![![1,-1],![0,0]], ![![0,0],![1,1]], ![![0,0],![1,-1]]],
     ![![![1,0],![1,0]], ![![1,0],![-1,0]], ![![0,1],![0,1]], ![![0,1],![0,-1]]],
     ![![![0,1],![-1,0]], ![![0,1],![1,0]], ![![1,0],![0,-1]], ![![1,0],![0,1]]]] :
    Fin 3 → Fin 4 → Fin 2 → Fin 2 → ℤ) j t u.1 u.2

def kr : Fin 3 → ℤ := ![4, 1, 1]

/-- Complex versions. -/
def rw (i : Fin 3) (t : Fin 4) : Q2 → ℂ := fun u => ((rwZ i t u : ℤ) : ℂ)
def cw (j : Fin 3) (t : Fin 4) : Q2 → ℂ := fun u => ((cwZ j t u : ℤ) : ℂ)
noncomputable def rc (i : Fin 3) : ℂ := ((kr i : ℤ) : ℂ) / 4

lemma map_add_int (M N : Matrix Q2 Q2 ℤ) : (M + N).map φ = M.map φ + N.map φ :=
  Matrix.map_add _ (map_add _) M N

lemma map_smul_int (z : ℤ) (M : Matrix Q2 Q2 ℤ) : (z • M).map φ = (z : ℂ) • M.map φ := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    smul_eq_mul, map_mul, eq_intCast]

lemma map_one_int : (1 : Matrix Q2 Q2 ℤ).map φ = 1 := Matrix.map_one _ (map_zero _) (map_one _)

lemma map_vecMulVec_int (a : Q2 → ℤ) :
    (vecMulVec a a).map φ = vecMulVec (fun u => (a u : ℂ)) (star (fun u => (a u : ℂ))) := by
  ext; simp [vecMulVec]

lemma rowZ_id (i : Fin 3) (t : Fin 4) :
    (1 : Matrix Q2 Q2 ℤ) + ((rowTriple t 0 : ℤˣ) : ℤ) • OZ i 0 + ((rowTriple t 1 : ℤˣ) : ℤ) • OZ i 1 +
      ((rowTriple t 2 : ℤˣ) : ℤ) • OZ i 2 = kr i • vecMulVec (rwZ i t) (rwZ i t) := by
  fin_cases i <;> fin_cases t <;> decide

lemma colZ_id (j : Fin 3) (t : Fin 4) :
    (1 : Matrix Q2 Q2 ℤ) + ((colTriple j t 0 : ℤˣ) : ℤ) • OZ 0 j +
      ((colTriple j t 1 : ℤˣ) : ℤ) • OZ 1 j + ((colTriple j t 2 : ℤˣ) : ℤ) • OZ 2 j =
        (2 : ℤ) • vecMulVec (cwZ j t) (cwZ j t) := by
  fin_cases j <;> fin_cases t <;> decide

lemma rowProj_eq (i : Fin 3) (t : Fin 4) :
    rowProj i (rowTriple t) = rc i • vecMulVec (rw i t) (star (rw i t)) := by
  have hC := congrArg (fun M => M.map φ) (rowZ_id i t)
  simp only [map_add_int, map_smul_int, map_one_int, map_vecMulVec_int] at hC
  rw [rowProj_lin i _ (by fin_cases t <;> decide), msObs_eq, msObs_eq, msObs_eq]
  unfold signC
  rw [hC, smul_smul]
  unfold rc rw
  congr 1
  ring

lemma colProj_eq (j : Fin 3) (t : Fin 4) :
    colProj j (colTriple j t) = (1 / 2 : ℂ) • vecMulVec (cw j t) (star (cw j t)) := by
  have hC := congrArg (fun M => M.map φ) (colZ_id j t)
  simp only [map_add_int, map_smul_int, map_one_int, map_vecMulVec_int] at hC
  rw [colProj_lin j _ (by fin_cases j <;> fin_cases t <;> decide), msObs_eq, msObs_eq, msObs_eq]
  unfold signC
  rw [hC, smul_smul]
  unfold cw
  congr 1
  push_cast
  ring

/-! ### The effects as rank-one operators -/

/-- `|⊥⟩`. -/
def eb : HF → ℂ := fun h => if h = none then 1 else 0

/-- Embedding of a vector of `ℂ²⊗ℂ²` into `H`. -/
def embV (w : Q2 → ℂ) : HF → ℂ := fun h =>
  match h with
  | none => 0
  | some u => w u

lemma flagProj_eq : flagProj = vecMulVec eb (star eb) := by
  ext h h'
  cases h <;> cases h' <;> simp [flagProj, eb, vecMulVec]

lemma emb_eq (c : ℂ) (w : Q2 → ℂ) :
    emb (c • vecMulVec w (star w)) = c • vecMulVec (embV w) (star (embV w)) := by
  ext h h'
  cases h <;> cases h' <;> simp [emb, embV, vecMulVec]

/-- Alice's effect vectors. -/
noncomputable def aV : QA → Fin 5 → HF → ℂ
  | .R i => ![eb, embV (rw i 0), embV (rw i 1), embV (rw i 2), embV (rw i 3)]
  | .T x => ![tvec x 1, tvec x (-1), embV (cw 0 (bridgeIdx x 2)), embV (cw 0 (bridgeIdx x 3)),
      embV (cw 0 (bridgeIdx x 4))]

/-- Alice's effect weights. -/
noncomputable def aC : QA → Fin 5 → ℂ
  | .R i => ![1, rc i, rc i, rc i, rc i]
  | .T _ => ![1, 1, 1 / 2, 1 / 2, 1 / 2]

/-- Bob's effect vectors (unconjugated picture). -/
noncomputable def bV : QB → Fin 5 → HF → ℂ
  | .C j => ![eb, embV (cw j 0), embV (cw j 1), embV (cw j 2), embV (cw j 3)]
  | .U y => ![uvec y 1, uvec y (-1), embV (rw 0 (bridgeIdx y 2)), embV (rw 0 (bridgeIdx y 3)),
      embV (rw 0 (bridgeIdx y 4))]

/-- Bob's effect weights. -/
noncomputable def bC : QB → Fin 5 → ℂ
  | .C _ => ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2]
  | .U _ => ![1, 1, 1, 1, 1]

lemma colProj0_eq (t : Fin 4) :
    colProj 0 (rowTriple t) = (1 / 2 : ℂ) • vecMulVec (cw 0 t) (star (cw 0 t)) := by
  have := colProj_eq 0 t
  simpa [colTriple] using this

lemma rowProj0_eq (t : Fin 4) :
    rowProj 0 (rowTriple t) = vecMulVec (rw 0 t) (star (rw 0 t)) := by
  have := rowProj_eq 0 t
  have h1 : rc 0 = 1 := by simp [rc, kr]
  rwa [h1, one_smul] at this

lemma idealM_eq (q : QA) (k : Fin 5) :
    idealM q k = aC q k • vecMulVec (aV q k) (star (aV q k)) := by
  rcases q with i | x
  · fin_cases k
    · simp [idealM, decA, aC, aV, flagProj_eq]
    all_goals
      simp only [idealM, decA, aC, aV]
      simp
      rw [rowProj_eq, emb_eq]
  · fin_cases k
    · simp [idealM, decA, aC, aV, ketBra]
    · simp [idealM, decA, aC, aV, ketBra]
    all_goals
      simp [idealM, decA, aC, aV]
      rw [colProj0_eq, emb_eq]
      norm_num

lemma idealN_eq (r : QB) (k : Fin 5) :
    idealN r k = bC r k • vecMulVec (bV r k) (star (bV r k)) := by
  rcases r with j | y
  · fin_cases k
    · simp [idealN, decB, bC, bV, flagProj_eq]
    all_goals
      simp only [idealN, decB, bC, bV]
      simp
      rw [colProj_eq, emb_eq]
      norm_num
  · fin_cases k
    · simp [idealN, decB, bC, bV, ketBra]
    · simp [idealN, decB, bC, bV, ketBra]
    all_goals
      simp [idealN, decB, bC, bV]
      rw [rowProj0_eq, ← one_smul ℂ (vecMulVec (rw 0 _) (star (rw 0 _))), emb_eq]
      simp


lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma sqrt2_pow4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sqrt2_sq]; norm_num

lemma sqrt2_mul_inv_cube :
    ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) ^ 3)⁻¹ = 1 / 2 := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) by ring,
    sqrt2_sq]
  field_simp

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, sqrt2_sq]; norm_num

lemma b02 : bridgeIdx 0 2 = 1 := by decide
lemma b03 : bridgeIdx 0 3 = 2 := by decide
lemma b04 : bridgeIdx 0 4 = 3 := by decide
lemma b12 : bridgeIdx 1 2 = 0 := by decide
lemma b13 : bridgeIdx 1 3 = 2 := by decide
lemma b14 : bridgeIdx 1 4 = 3 := by decide


/-! ### Completeness -/

lemma sum_rowProj (i : Fin 3) : ∑ t : Fin 4, rowProj i (rowTriple t) = 1 := by
  rw [Fin.sum_univ_four, rowProj_lin i _ (by decide), rowProj_lin i _ (by decide),
    rowProj_lin i _ (by decide), rowProj_lin i _ (by decide)]
  simp only [rowTriple, signC]
  simp
  module

lemma sum_colProj (j : Fin 3) : ∑ t : Fin 4, colProj j (colTriple j t) = 1 := by
  rw [Fin.sum_univ_four, colProj_lin j _ (by fin_cases j <;> decide),
    colProj_lin j _ (by fin_cases j <;> decide), colProj_lin j _ (by fin_cases j <;> decide),
    colProj_lin j _ (by fin_cases j <;> decide)]
  fin_cases j <;> simp [colTriple, rowTriple, oddTriple, signC] <;> module

lemma emb_sum4 (P : Fin 4 → Matrix Q2 Q2 ℂ) : ∑ t, emb (P t) = emb (∑ t, P t) := by
  ext h h'
  cases h <;> cases h' <;> simp [emb, Matrix.sum_apply]

lemma emb_add (P Q : Matrix Q2 Q2 ℂ) : emb P + emb Q = emb (P + Q) := by
  ext h h'
  cases h <;> cases h' <;> simp [emb]

lemma flag_add_emb_one : flagProj + emb 1 = 1 := by
  ext h h'
  cases h <;> cases h' <;> simp [flagProj, emb, Matrix.one_apply]

lemma sumM_R (i : Fin 3) : ∑ k, idealM (.R i) k = 1 := by
  rw [Fin.sum_univ_succ]
  have h0 : idealM (.R i) 0 = flagProj := by simp [idealM, decA]
  have hs : ∀ t : Fin 4, idealM (.R i) t.succ = emb (rowProj i (rowTriple t)) := by
    intro t; simp [idealM, decA]
  simp_rw [h0, hs]
  rw [emb_sum4, sum_rowProj, flag_add_emb_one]

lemma sumN_C (j : Fin 3) : ∑ k, idealN (.C j) k = 1 := by
  rw [Fin.sum_univ_succ]
  have h0 : idealN (.C j) 0 = flagProj := by simp [idealN, decB]
  have hs : ∀ t : Fin 4, idealN (.C j) t.succ = emb (colProj j (colTriple j t)) := by
    intro t; simp [idealN, decB]
  simp_rw [h0, hs]
  rw [emb_sum4, sum_colProj, flag_add_emb_one]

set_option maxHeartbeats 4000000 in
lemma tvec_pair (x : Fin 2) :
    ketBra (tvec x 1) + ketBra (tvec x (-1)) = flagProj + emb (colProj 0 (rowTriple (x.castSucc.castSucc))) := by
  rw [show rowTriple (x.castSucc.castSucc) = colTriple 0 (x.castSucc.castSucc) by simp [colTriple],
    colProj_eq]
  ext h h'
  rcases h with _ | ⟨a, b⟩ <;> rcases h' with _ | ⟨c, d⟩ <;> fin_cases x <;>
    (try fin_cases a) <;> (try fin_cases b) <;> (try fin_cases c) <;> (try fin_cases d) <;>
    simp [ketBra, vecMulVec, tvec, cvec, signC, flagProj, emb, cw, cwZ] <;> ring_nf <;>
      (try simp [sqrt2_sq, sqrt2_pow4, sqrt2_inv_sq]) <;> (try norm_num)

set_option maxHeartbeats 4000000 in
lemma uvec_pair (y : Fin 2) :
    ketBra (uvec y 1) + ketBra (uvec y (-1)) = flagProj + emb (rowProj 0 (rowTriple (y.castSucc.castSucc))) := by
  rw [rowProj0_eq]
  ext h h'
  rcases h with _ | ⟨a, b⟩ <;> rcases h' with _ | ⟨c, d⟩ <;> fin_cases y <;>
    (try fin_cases a) <;> (try fin_cases b) <;> (try fin_cases c) <;> (try fin_cases d) <;>
    simp [ketBra, vecMulVec, uvec, rvec, signC, flagProj, emb, rw, rwZ] <;> ring_nf <;>
      (try simp [sqrt2_sq, sqrt2_pow4, sqrt2_inv_sq]) <;> (try norm_num)

lemma sumM_T (x : Fin 2) : ∑ k, idealM (.T x) k = 1 := by
  rw [Fin.sum_univ_five]
  have hcol := sum_colProj 0
  simp only [colTriple, show ((0 : Fin 3) = 2) = False by decide, if_false] at hcol
  rw [Fin.sum_univ_four] at hcol
  fin_cases x
  · simp only [idealM, decA]
    simp [b02, b03, b04]
    rw [show ketBra (tvec 0 1) + ketBra (tvec 0 (-1)) = flagProj + emb (colProj 0 (rowTriple 0))
      from tvec_pair 0]
    rw [← flag_add_emb_one, ← hcol, ← emb_add, ← emb_add, ← emb_add]
    abel
  · simp only [idealM, decA]
    simp [b12, b13, b14]
    rw [show ketBra (tvec 1 1) + ketBra (tvec 1 (-1)) = flagProj + emb (colProj 0 (rowTriple 1))
      from tvec_pair 1]
    rw [← flag_add_emb_one, ← hcol, ← emb_add, ← emb_add, ← emb_add]
    abel

lemma sumN_U (y : Fin 2) : ∑ k, idealN (.U y) k = 1 := by
  rw [Fin.sum_univ_five]
  have hrow := sum_rowProj 0
  rw [Fin.sum_univ_four] at hrow
  fin_cases y
  · simp only [idealN, decB]
    simp [b02, b03, b04]
    rw [show ketBra (uvec 0 1) + ketBra (uvec 0 (-1)) = flagProj + emb (rowProj 0 (rowTriple 0))
      from uvec_pair 0]
    rw [← flag_add_emb_one, ← hrow, ← emb_add, ← emb_add, ← emb_add]
    abel
  · simp only [idealN, decB]
    simp [b12, b13, b14]
    rw [show ketBra (uvec 1 1) + ketBra (uvec 1 (-1)) = flagProj + emb (rowProj 0 (rowTriple 1))
      from uvec_pair 1]
    rw [← flag_add_emb_one, ← hrow, ← emb_add, ← emb_add, ← emb_add]
    abel

/-! ### Conjugated effects -/

lemma conjEff_rank1 (c : ℂ) (v : HF → ℂ) :
    conjEff (c • vecMulVec v (star v)) = star c • vecMulVec (star v) (star (star v)) := by
  ext h h'
  simp [conjEff, vecMulVec]

lemma conjEff_sum (F : Fin 5 → Matrix HF HF ℂ) : ∑ k, conjEff (F k) = conjEff (∑ k, F k) := by
  ext h h'
  simp [conjEff, Matrix.sum_apply]

lemma conjEff_one : conjEff (1 : Matrix HF HF ℂ) = 1 := by
  ext h h'
  simp [conjEff, Matrix.one_apply]

/-! ### Correlations -/

section corrSec

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

lemma corr_add_left (ψ : ιA × ιB → ℂ) (E E' : Matrix ιA ιA ℂ) (F : Matrix ιB ιB ℂ) :
    corr ψ (E + E') F = corr ψ E F + corr ψ E' F := by
  unfold corr
  rw [add_kronecker, add_mulVec, dotProduct_add, Complex.add_re]

lemma corr_add_right (ψ : ιA × ιB → ℂ) (E : Matrix ιA ιA ℂ) (F F' : Matrix ιB ιB ℂ) :
    corr ψ E (F + F') = corr ψ E F + corr ψ E F' := by
  unfold corr
  rw [kronecker_add, add_mulVec, dotProduct_add, Complex.add_re]

lemma corr_sum_left (ψ : ιA × ιB → ℂ) {α : Type} (s : Finset α) (E : α → Matrix ιA ιA ℂ)
    (F : Matrix ιB ιB ℂ) : corr ψ (∑ a ∈ s, E a) F = ∑ a ∈ s, corr ψ (E a) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [corr, zero_kronecker]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, corr_add_left, ih]

lemma corr_sum_right (ψ : ιA × ιB → ℂ) {β : Type} (s : Finset β) (E : Matrix ιA ιA ℂ)
    (F : β → Matrix ιB ιB ℂ) : corr ψ E (∑ b ∈ s, F b) = ∑ b ∈ s, corr ψ E (F b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [corr, kronecker_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, corr_add_right, ih]

lemma corr_one (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) : corr ψ 1 1 = 1 := by
  unfold corr
  rw [one_kronecker_one, one_mulVec]
  unfold IsUnitVec at hψ
  rw [← hψ, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma corr_rank1_zero (ψ : ιA × ιB → ℂ) (cA cB : ℂ) (a : ιA → ℂ) (b : ιB → ℂ)
    (h : star ψ ⬝ᵥ (fun p => a p.1 * b p.2) = 0) :
    corr ψ (cA • vecMulVec a (star a)) (cB • vecMulVec b (star b)) = 0 := by
  unfold corr
  have hk : (cA • vecMulVec a (star a)) ⊗ₖ (cB • vecMulVec b (star b)) =
      (cA * cB) • vecMulVec (fun p : ιA × ιB => a p.1 * b p.2)
        (star (fun p : ιA × ιB => a p.1 * b p.2)) := by
    ext p p'
    simp [kroneckerMap_apply, vecMulVec]
    ring
  rw [hk, Matrix.smul_mulVec, dotProduct_smul]
  have : vecMulVec (fun p : ιA × ιB => a p.1 * b p.2) (star (fun p : ιA × ιB => a p.1 * b p.2)) *ᵥ ψ
      = (star (fun p : ιA × ιB => a p.1 * b p.2) ⬝ᵥ ψ) • (fun p : ιA × ιB => a p.1 * b p.2) := by
    ext p
    simp only [mulVec, dotProduct, vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p' _ => ?_)
    ring
  rw [this, dotProduct_smul, h, smul_zero, smul_zero, Complex.zero_re]

end corrSec


/-! ### The shared state -/

lemma psiFMS_unit : IsUnitVec psiFMS := by
  unfold IsUnitVec
  simp [Fintype.sum_prod_type, Fintype.sum_option, psiFMS, Fin.sum_univ_two]
  have h2 : (Real.sqrt 2 / 3) ^ 2 = 2 / 9 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  try simp only [abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [h2]
  norm_num

lemma psi_dot (w : HF × HF → ℂ) :
    star psiFMS ⬝ᵥ w = (1 / 3 : ℂ) * w (none, none) +
      ((Real.sqrt 2 : ℝ) : ℂ) / 3 * ∑ u : Q2, w (some u, some u) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_option]
  simp [psiFMS]
  simp only [map_ofNat]
  ring

/-- The quantity that must vanish on losing answer pairs. -/
noncomputable def ipz (a b : HF → ℂ) : ℂ :=
  (1 / 3 : ℂ) * (a none * star (b none)) +
    ((Real.sqrt 2 : ℝ) : ℂ) / 3 * ∑ u : Q2, a (some u) * star (b (some u))

lemma orth_int : ∀ i j : Fin 3, ∀ t t' : Fin 4, rowTriple t j ≠ colTriple j t' i →
    ∑ u : Q2, rwZ i t u * cwZ j t' u = 0 := by decide

lemma ipz_eb_embV (w : Q2 → ℂ) : ipz eb (embV w) = 0 := by
  simp [ipz, eb, embV]

lemma ipz_embV_eb (w : Q2 → ℂ) : ipz (embV w) eb = 0 := by
  simp [ipz, eb, embV]

lemma ipz_embV (a b : Q2 → ℂ) :
    ipz (embV a) (embV b) = ((Real.sqrt 2 : ℝ) : ℂ) / 3 * ∑ u, a u * star (b u) := by
  simp [ipz, embV]

lemma aV_R_succ (i : Fin 3) (t : Fin 4) : aV (.R i) t.succ = embV (rw i t) := by
  fin_cases t <;> rfl

lemma bV_C_succ (j : Fin 3) (t : Fin 4) : bV (.C j) t.succ = embV (cw j t) := by
  fin_cases t <;> rfl

lemma V_RC_succ (i j : Fin 3) (t t' : Fin 4) :
    gFMS.V (.R i) (.C j) t.succ t'.succ = decide (rowTriple t j = colTriple j t' i) := by
  simp [gFMS, fmsWin, decA, decB]

lemma lose_RC (i j : Fin 3) (a b : Fin 5) (h : gFMS.V (.R i) (.C j) a b = false) :
    ipz (aV (.R i) a) (bV (.C j) b) = 0 := by
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero =>
      exfalso; revert h
      fin_cases i <;> fin_cases j <;> decide
    | succ t' => rw [bV_C_succ]; exact ipz_eb_embV _
  | succ t =>
    cases b using Fin.cases with
    | zero => rw [aV_R_succ]; exact ipz_embV_eb _
    | succ t' =>
      rw [aV_R_succ, bV_C_succ, ipz_embV]
      rw [V_RC_succ] at h
      have hne : rowTriple t j ≠ colTriple j t' i := by simpa using h
      have h0 := orth_int i j t t' hne
      have : ∑ u, rw i t u * star (cw j t' u) = ((∑ u : Q2, rwZ i t u * cwZ j t' u : ℤ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp [rw, cw]
      rw [this, h0]
      simp

set_option maxHeartbeats 8000000 in
lemma lose_TC (x : Fin 2) (j : Fin 3) (a b : Fin 5) (h : gFMS.V (.T x) (.C j) a b = false) :
    ipz (aV (.T x) a) (bV (.C j) b) = 0 := by
  fin_cases x <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    first
      | (exfalso; revert h; decide)
      | (simp [ipz, aV, bV, eb, embV, cw, cwZ, tvec, cvec, signC, b02, b03, b04, b12, b13, b14,
          Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf <;>
          (try simp [sqrt2_sq, sqrt2_pow4, sqrt2_inv_sq]) <;> (try norm_num))

set_option maxHeartbeats 8000000 in
lemma lose_RU (i : Fin 3) (y : Fin 2) (a b : Fin 5) (h : gFMS.V (.R i) (.U y) a b = false) :
    ipz (aV (.R i) a) (bV (.U y) b) = 0 := by
  fin_cases i <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    first
      | (exfalso; revert h; decide)
      | (simp [ipz, aV, bV, eb, embV, rw, rwZ, uvec, rvec, signC, b02, b03, b04, b12, b13, b14,
          Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf <;>
          (try simp [sqrt2_sq, sqrt2_pow4, sqrt2_inv_sq]) <;> (try norm_num))

set_option maxHeartbeats 8000000 in
lemma lose_TU (x y : Fin 2) (a b : Fin 5) (h : gFMS.V (.T x) (.U y) a b = false) :
    ipz (aV (.T x) a) (bV (.U y) b) = 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    first
      | (exfalso; revert h; decide)
      | (simp [ipz, aV, bV, eb, embV, tvec, cvec, uvec, rvec, signC, Fintype.sum_prod_type,
          Fin.sum_univ_two] <;> ring_nf <;>
          (try simp [sqrt2_sq, sqrt2_pow4, sqrt2_inv_sq, sqrt2_mul_inv_cube]) <;> (try norm_num))


lemma lose (q : QA) (r : QB) (a b : Fin 5) (h : gFMS.V q r a b = false) :
    ipz (aV q a) (bV r b) = 0 := by
  rcases q with i | x <;> rcases r with j | y
  · exact lose_RC i j a b h
  · exact lose_RU i y a b h
  · exact lose_TC x j a b h
  · exact lose_TU x y a b h

lemma corr_lose (q : QA) (r : QB) (a b : Fin 5) (h : gFMS.V q r a b = false) :
    corr psiFMS (idealM q a) (conjEff (idealN r b)) = 0 := by
  rw [idealM_eq, idealN_eq, conjEff_rank1]
  apply corr_rank1_zero
  rw [psi_dot]
  have := lose q r a b h
  unfold ipz at this
  simpa [Pi.star_apply] using this

lemma aC_nonneg (q : QA) (k : Fin 5) : 0 ≤ aC q k := by
  rcases q with i | x <;> fin_cases k <;> (try fin_cases i) <;>
    simp [aC, rc, kr, Complex.nonneg_iff] <;> norm_num

lemma bC_nonneg (r : QB) (k : Fin 5) : 0 ≤ star (bC r k) := by
  rcases r with j | y <;> fin_cases k <;>
    simp [bC, Complex.nonneg_iff] <;> norm_num

lemma povmM (q : QA) : IsPOVM (idealM q) := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [idealM_eq]
    exact (posSemidef_vecMulVec_self_star _).smul (aC_nonneg q k)
  · rcases q with i | x
    · exact sumM_R i
    · exact sumM_T x

lemma povmN (r : QB) : IsPOVM (fun b => conjEff (idealN r b)) := by
  refine ⟨fun k => ?_, ?_⟩
  · show (conjEff (idealN r k)).PosSemidef
    rw [idealN_eq, conjEff_rank1]
    exact (posSemidef_vecMulVec_self_star _).smul (bC_nonneg r k)
  · show ∑ k, conjEff (idealN r k) = 1
    rw [conjEff_sum]
    rcases r with j | y
    · rw [sumN_C j, conjEff_one]
    · rw [sumN_U y, conjEff_one]

end P1

open P1 in
/-- Proposition 1, arXiv:2610.06512v1, p. 10. The state (12) and the measurements of Section 3.2
(Alice `M^q_a`, Bob the complex conjugates of `N^r_b`) form a strategy for `G_FMS`: `ψ` is a unit
vector, every measurement is a POVM, and it wins `G_FMS` with probability one. -/
theorem solution :
    IsUnitVec psiFMS ∧ (∀ q, IsPOVM (idealM q)) ∧ (∀ r, IsPOVM (fun b => conjEff (idealN r b))) ∧
      winProbOf gFMS psiFMS idealM (fun r b => conjEff (idealN r b)) = 1 := by
  refine ⟨psiFMS_unit, povmM, povmN, ?_⟩
  unfold winProbOf
  have hqr : ∀ q r, (∑ a, ∑ b, if gFMS.V q r a b then
      corr psiFMS (idealM q a) (conjEff (idealN r b)) else 0) = 1 := by
    intro q r
    have h1 : ∀ a b, (if gFMS.V q r a b then corr psiFMS (idealM q a) (conjEff (idealN r b)) else 0)
        = corr psiFMS (idealM q a) (conjEff (idealN r b)) := by
      intro a b
      cases hV : gFMS.V q r a b
      · rw [corr_lose q r a b hV]; simp
      · simp
    simp_rw [h1]
    have h2 : ∀ a, ∑ b, corr psiFMS (idealM q a) (conjEff (idealN r b)) =
        corr psiFMS (idealM q a) (∑ b, conjEff (idealN r b)) := fun a =>
      (corr_sum_right _ _ _ _).symm
    simp_rw [h2]
    rw [← corr_sum_left, (povmM q).2, (povmN r).2, corr_one _ psiFMS_unit]
  simp_rw [hqr]
  have hA : Fintype.card QA = 5 := by decide
  have hB : Fintype.card QB = 5 := by decide
  simp [gFMS, hA, hB]
  norm_num
