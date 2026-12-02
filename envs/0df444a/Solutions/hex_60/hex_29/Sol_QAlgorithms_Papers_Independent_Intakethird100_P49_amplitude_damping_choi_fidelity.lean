-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P49.amplitude_damping_choi_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:25.098149+00:00
-- url     : https://prove2.me/submissions/f5715139-f19c-4be3-aada-3c581ad55bc2

import Definitions.hex_1d.hex_ec.Def_QAlgorithms_Papers_Independent_Intakethird100_P49
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2000
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate
open Matrix
open QAlgorithms QAlgorithms.Papers.Independent.Bridge50.P25
  QAlgorithms.Papers.Independent.Support50.P07 QAlgorithms.Papers.Independent.Intakethird100.P49

namespace Round5BroadDamping
def broad_dampVec (p : ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun z => if z = (0,0) then 1 else if z = (1,1) then (Real.sqrt (1-p) : ℂ) else 0
def broad_jumpVec : Fin 2 × Fin 2 → ℂ := fun z => if z = (1,0) then 1 else 0
def broad_dampP (p : ℝ) := vecMulVec (broad_dampVec p) (star (broad_dampVec p))
def broad_jumpP := vecMulVec broad_jumpVec (star broad_jumpVec)

theorem broad_damp_inner (p q : ℝ) :
    star (broad_dampVec p) ⬝ᵥ broad_dampVec q =
      ((1 + Real.sqrt (1-p) * Real.sqrt (1-q) : ℝ) : ℂ) := by
  simp [broad_dampVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem broad_damp_square (p : ℝ) (hp : p ≤ 1) :
    broad_dampP p * broad_dampP p = ((2-p : ℝ) : ℂ) • broad_dampP p := by
  simp only [broad_dampP, vecMulVec_mul_vecMulVec, broad_damp_inner, vecMulVec_smul]
  rw [Real.mul_self_sqrt (sub_nonneg.mpr hp)]
  congr 2
  ring

theorem broad_jump_square : broad_jumpP * broad_jumpP = broad_jumpP := by
  simp [broad_jumpP, vecMulVec_mul_vecMulVec, broad_jumpVec,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem broad_damp_jump (p : ℝ) : broad_dampP p * broad_jumpP = 0 := by
  simp [broad_dampP, broad_jumpP, vecMulVec_mul_vecMulVec, broad_dampVec, broad_jumpVec,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem broad_jump_damp (p : ℝ) : broad_jumpP * broad_dampP p = 0 := by
  simp [broad_dampP, broad_jumpP, vecMulVec_mul_vecMulVec, broad_dampVec, broad_jumpVec,
    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem broad_damp_sandwich (p q : ℝ) :
    broad_dampP p * broad_dampP q * broad_dampP p =
      (((1 + Real.sqrt (1-p) * Real.sqrt (1-q))^2 : ℝ) : ℂ) • broad_dampP p := by
  dsimp only [broad_dampP]
  rw [vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, smul_dotProduct,
    broad_damp_inner, broad_damp_inner, vecMulVec_smul]
  simp only [smul_eq_mul, ← Complex.ofReal_mul]
  congr 2
  ring

theorem broad_cfc_sqrt_of_square {I : Type*} [Fintype I] [DecidableEq I]
    (A M : Matrix I I ℂ) (hA : A.PosSemidef) (hAA : A * A = M) :
    cfc Real.sqrt M = A := by
  have hM : M.PosSemidef := by
    rw [← hAA]
    simpa only [hA.isHermitian.eq] using posSemidef_conjTranspose_mul_self A
  have hbridge : CFC.sqrt M = cfc Real.sqrt M := by
    rw [CFC.sqrt_eq_real_sqrt M hM.nonneg]
    exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)
  rw [← hbridge]
  exact CFC.sqrt_unique hAA hA.nonneg


end Round5BroadDamping

namespace Round5BroadDamping

theorem broad_damp_choi (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    normalizedChannelChoi (amplitudeDampingChannel p) =
      ((1 / 2 : ℝ) : ℂ) • broad_dampP p + ((p/2 : ℝ) : ℂ) • broad_jumpP := by
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hBell (a b : Fin 2 × Fin 2) :
      pureDensity (finiteMaxEntangled (Fin 2)) a b =
        if a.1 = a.2 ∧ b.1 = b.2 then (1/2 : ℂ) else 0 := by
    simp only [pureDensity, finiteMaxEntangled, Fintype.card_fin, of_apply]
    by_cases ha : a.1 = a.2 <;> by_cases hb : b.1 = b.2 <;> simp [ha,hb,← mul_inv,hs2]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [normalizedChannelChoi, idTensorSuperop, amplitudeDampingChannel, twoKrausChannel,
    krausApply, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [hBell, broad_dampP, broad_jumpP, broad_dampVec, broad_jumpVec, vecMulVec,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hp.1, Real.mul_self_sqrt (sub_nonneg.mpr hp.2)] <;> ring_nf <;>
    simp only [← Complex.ofReal_pow, Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2),
      Complex.ofReal_sub, Complex.ofReal_one] <;> ring

theorem broad_damp_comb_square (p a b : ℝ) (hp : p ≤ 1) :
    ((a : ℂ) • broad_dampP p + (b : ℂ) • broad_jumpP) *
      ((a : ℂ) • broad_dampP p + (b : ℂ) • broad_jumpP) =
      ((a*a*(2-p) : ℝ) : ℂ) • broad_dampP p + ((b*b : ℝ) : ℂ) • broad_jumpP := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, broad_damp_square p hp,
    broad_damp_jump, broad_jump_damp, broad_jump_square, smul_zero, add_zero, zero_add,
    smul_smul, ← Complex.ofReal_mul]

theorem broad_damp_comb_pos (p a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a : ℂ) • broad_dampP p + (b : ℂ) • broad_jumpP).PosSemidef :=
  ((posSemidef_vecMulVec_self_star (broad_dampVec p)).smul
    (Complex.zero_le_real.mpr ha)).add
    ((posSemidef_vecMulVec_self_star broad_jumpVec).smul (Complex.zero_le_real.mpr hb))

theorem broad_damp_comb_sandwich (p q a b : ℝ) :
    ((a : ℂ) • broad_dampP p + (b : ℂ) • broad_jumpP) *
      (((1/2 : ℝ) : ℂ) • broad_dampP q + ((q/2 : ℝ) : ℂ) • broad_jumpP) *
      ((a : ℂ) • broad_dampP p + (b : ℂ) • broad_jumpP) =
      ((a*a*(1 + Real.sqrt (1-p)*Real.sqrt (1-q))^2/2 : ℝ) : ℂ) • broad_dampP p +
      ((b*b*q/2 : ℝ) : ℂ) • broad_jumpP := by
  have hcross : broad_dampP p * broad_dampP q * broad_jumpP = 0 := by
    rw [Matrix.mul_assoc, broad_damp_jump, mul_zero]
  simp only [add_mul, mul_add, smul_add, smul_mul_smul_comm, broad_damp_jump,
    broad_jump_damp, broad_jump_square, zero_mul, mul_zero, smul_zero, add_zero, zero_add,
    broad_damp_sandwich, hcross, smul_smul, ← Complex.ofReal_mul]
  congr 2 <;> congr 1 <;> ring

end Round5BroadDamping

open Round5BroadDamping

theorem solution (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    rootFidelity (normalizedChannelChoi (amplitudeDampingChannel p))
      (normalizedChannelChoi (amplitudeDampingChannel q)) = dampingFidelity p q := by
  let t : ℝ := 2-p
  let k : ℝ := 1 + Real.sqrt (1-p)*Real.sqrt (1-q)
  let a : ℝ := Real.sqrt (1/(2*t))
  let b : ℝ := Real.sqrt (p/2)
  let c : ℝ := k/(2*t)
  let d : ℝ := Real.sqrt (p*q)/2
  have ht : 0 < t := by dsimp [t]; linarith [hp.2]
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hk : 0 ≤ k := by
    dsimp [k]
    positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc : 0 ≤ c := div_nonneg hk (by positivity)
  have hd : 0 ≤ d := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have haa : a*a = 1/(2*t) := Real.mul_self_sqrt (by positivity)
  have hbb : b*b = p/2 := Real.mul_self_sqrt (div_nonneg hp.1 (by norm_num))
  have hcc : c*c*t = a*a*k^2/2 := by
    rw [haa]
    dsimp [c]
    field_simp
  have hdd : d*d = b*b*q/2 := by
    rw [hbb]
    dsimp [d]
    have hs : Real.sqrt (p*q)*Real.sqrt (p*q) = p*q := Real.mul_self_sqrt (mul_nonneg hp.1 hq.1)
    nlinarith
  have haat : a*a*t = 1/2 := by
    rw [haa]
    field_simp
  have hS : cfc Real.sqrt (((1/2 : ℝ) : ℂ) • broad_dampP p +
      ((p/2 : ℝ) : ℂ) • broad_jumpP) =
      (a : ℂ) • broad_dampP p + (b : ℂ) • broad_jumpP := by
    apply broad_cfc_sqrt_of_square _ _ (broad_damp_comb_pos p a b ha hb)
    rw [broad_damp_comb_square p a b hp.2]
    change ((a*a*t : ℝ) : ℂ) • broad_dampP p + ((b*b : ℝ) : ℂ) • broad_jumpP = _
    rw [haat, hbb]
  have hT : cfc Real.sqrt (((a*a*k^2/2 : ℝ) : ℂ) • broad_dampP p +
      ((b*b*q/2 : ℝ) : ℂ) • broad_jumpP) =
      (c : ℂ) • broad_dampP p + (d : ℂ) • broad_jumpP := by
    apply broad_cfc_sqrt_of_square _ _ (broad_damp_comb_pos p c d hc hd)
    rw [broad_damp_comb_square p c d hp.2]
    change ((c*c*t : ℝ) : ℂ) • broad_dampP p + ((d*d : ℝ) : ℂ) • broad_jumpP = _
    rw [hcc, hdd]
  rw [broad_damp_choi p hp, broad_damp_choi q hq]
  unfold rootFidelity
  rw [hS, broad_damp_comb_sandwich]
  change (cfc Real.sqrt (((a*a*k^2/2 : ℝ) : ℂ) • broad_dampP p +
    ((b*b*q/2 : ℝ) : ℂ) • broad_jumpP)).trace.re = _
  rw [hT]
  have htrP : (broad_dampP p).trace = (t : ℂ) := by
    rw [broad_dampP, trace_vecMulVec, dotProduct_comm, broad_damp_inner,
      Real.mul_self_sqrt (sub_nonneg.mpr hp.2)]
    dsimp [t]
    congr 1
    ring
  have htrQ : broad_jumpP.trace = 1 := by
    simp [broad_jumpP, trace_vecMulVec, broad_jumpVec, dotProduct]
  simp only [Matrix.trace_add, Matrix.trace_smul, htrP, htrQ, smul_eq_mul,
    mul_one, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  unfold dampingFidelity
  rw [Real.sqrt_mul (sub_nonneg.mpr hp.2)]
  dsimp [c, d, k]
  field_simp

