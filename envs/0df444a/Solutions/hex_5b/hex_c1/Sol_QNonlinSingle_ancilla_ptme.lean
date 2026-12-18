-- Prove2me | solution 1 for QNonlinSingle.ancilla_ptme
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:14:00.415481+00:00
-- url     : https://prove2.me/submissions/37dae5c3-e5fe-4627-93bc-e992844e29ad
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_06.hex_58.Def_QNonlinSingle_PTME
import Theorems.hex_a7.hex_d2.Thm_QNonlinSingle_theorem_4
open MeasureTheory Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace AncAux

variable {nA1 nB na : ℕ}

/-- The register map `Ã ≅ A ⊗ a` on the extended `A` system. -/
def eAfun (x : Fin (dimA (nA1 + na) nB)) : Fin (dimA nA1 nB) × Fin (2 ^ na) :=
  ((splitA nA1 nB).symm (((qubitSplit nA1 na).symm (splitA (nA1 + na) nB x).1).1,
      (splitA (nA1 + na) nB x).2),
    ((qubitSplit nA1 na).symm (splitA (nA1 + na) nB x).1).2)

def eAinv (y : Fin (dimA nA1 nB) × Fin (2 ^ na)) : Fin (dimA (nA1 + na) nB) :=
  (splitA (nA1 + na) nB).symm (qubitSplit nA1 na ((splitA nA1 nB y.1).1, y.2),
    (splitA nA1 nB y.1).2)

def eA : Fin (dimA (nA1 + na) nB) ≃ Fin (dimA nA1 nB) × Fin (2 ^ na) where
  toFun := eAfun
  invFun := eAinv
  left_inv x := by
    unfold eAfun eAinv
    simp only [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv y := by
    unfold eAfun eAinv
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.mk.eta]

/-- The full register map `Ã B ≅ (A B) ⊗ a`. -/
def E : Fin (dimA (nA1 + na) nB) × Fin (2 ^ nB) ≃ (Fin (dimA nA1 nB) × Fin (2 ^ nB)) × Fin (2 ^ na) where
  toFun p := (((eA p.1).1, p.2), (eA p.1).2)
  invFun y := (eA.symm (y.1.1, y.2), y.1.2)
  left_inv p := by simp
  right_inv y := by simp

lemma ext_eq (ρ : OpAB nA1 nB) (ρa : Matrix (Fin (2 ^ na)) (Fin (2 ^ na)) ℂ) :
    ptAncExtend ρ ρa = (Matrix.kroneckerMap (· * ·) ρ ρa).submatrix E E := by
  ext p q
  rfl

lemma pt_ext (ρ : OpAB nA1 nB) (ρa : Matrix (Fin (2 ^ na)) (Fin (2 ^ na)) ℂ) :
    partialTransposeB (ptAncExtend ρ ρa) = ptAncExtend (partialTransposeB ρ) ρa := by
  ext p q
  rfl

lemma submatrix_pow {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (e : m ≃ n) (k : ℕ) :
    (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]

lemma trace_submatrix_eqv {m n : Type*} [Fintype m] [Fintype n] (M : Matrix n n ℂ) (e : m ≃ n) :
    (M.submatrix e e).trace = M.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

lemma kron_pow {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℕ) :
    (Matrix.kroneckerMap (· * ·) A B) ^ k = Matrix.kroneckerMap (· * ·) (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [Matrix.one_kronecker_one]
  | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]

lemma pure_pow (φ : Fin (2 ^ na) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (k : ℕ) (hk : 1 ≤ k) :
    (vecMulVec φ (star φ)) ^ k = vecMulVec φ (star φ) := by
  have h2 : vecMulVec φ (star φ) * vecMulVec φ (star φ) = vecMulVec φ (star φ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have : ∑ l, φ i * star φ l * (φ l * star φ j) = φ i * star φ j * (star φ ⬝ᵥ φ) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [Pi.star_apply]
      ring
    rw [this, hφ, mul_one]
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [pow_succ, ih h, h2]

lemma pure_trace (φ : Fin (2 ^ na) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    (vecMulVec φ (star φ)).trace = 1 := by
  rw [← hφ]
  unfold Matrix.trace dotProduct
  simp only [Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma ptMoment_ext (ρ : OpAB nA1 nB) (φ : Fin (2 ^ na) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (k : ℕ)
    (hk : 1 ≤ k) :
    ptMoment (ptAncExtend ρ (vecMulVec φ (star φ))) k = ptMoment ρ k := by
  unfold ptMoment moment
  rw [pt_ext, ext_eq, submatrix_pow, trace_submatrix_eqv, kron_pow, Matrix.trace_kronecker,
    pure_pow φ hφ k hk, pure_trace φ hφ, mul_one]

lemma density_ext (ρ : OpAB nA1 nB) (hρ : IsDensity ρ) (φ : Fin (2 ^ na) → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1) : IsDensity (ptAncExtend ρ (vecMulVec φ (star φ))) := by
  rw [ext_eq]
  refine ⟨?_, ?_⟩
  · exact (hρ.1.kronecker (Matrix.posSemidef_vecMulVec_self_star φ)).submatrix _
  · rw [trace_submatrix_eqv, Matrix.trace_kronecker, hρ.2, pure_trace φ hφ, mul_one]

end AncAux
namespace AncAux

lemma two_pow_ge (y : ℝ) (hy : 0 < y) : y ≤ (2:ℝ) ^ (⌈Real.logb 2 y⌉₊) := by
  have h1 : Real.logb 2 y ≤ (⌈Real.logb 2 y⌉₊ : ℝ) := Nat.le_ceil _
  calc y = (2:ℝ) ^ (Real.logb 2 y) := (Real.rpow_logb (by norm_num) (by norm_num) hy).symm
    _ ≤ (2:ℝ) ^ ((⌈Real.logb 2 y⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = (2:ℝ) ^ (⌈Real.logb 2 y⌉₊) := Real.rpow_natCast _ _

lemma two_pow_le (y : ℝ) (hy : 0 < y) : (2:ℝ) ^ (⌈Real.logb 2 y⌉₊) ≤ max 1 (2 * y) := by
  rcases le_or_gt (Real.logb 2 y) 0 with h | h
  · rw [Nat.ceil_eq_zero.mpr h, pow_zero]; exact le_max_left _ _
  · have h1 : (⌈Real.logb 2 y⌉₊ : ℝ) < Real.logb 2 y + 1 := Nat.ceil_lt_add_one h.le
    have : (2:ℝ) ^ (⌈Real.logb 2 y⌉₊) ≤ 2 * y := by
      rw [← Real.rpow_natCast]
      calc (2:ℝ) ^ ((⌈Real.logb 2 y⌉₊ : ℕ) : ℝ) ≤ (2:ℝ) ^ (Real.logb 2 y + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
        _ = 2 * y := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy,
              Real.rpow_one]
            ring
    exact le_trans this (le_max_right _ _)

lemma na_le (K Ξ ε : ℝ) (hK : 1 ≤ K) (hΞ0 : 0 < Ξ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΞ : Ξ ≤ 1 / ε ^ 2) :
    (⌈Real.logb 2 (K * Ξ)⌉₊ : ℝ) ≤ 2 * Real.logb 2 (1 / ε) + (Real.logb 2 K + 1) := by
  have hl1 : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hlK : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK
  rcases le_or_gt (Real.logb 2 (K * Ξ)) 0 with h | h
  · rw [Nat.ceil_eq_zero.mpr h]; push_cast; linarith
  · have h1 : (⌈Real.logb 2 (K * Ξ)⌉₊ : ℝ) < Real.logb 2 (K * Ξ) + 1 := Nat.ceil_lt_add_one h.le
    have h2 : Real.logb 2 (K * Ξ) = Real.logb 2 K + Real.logb 2 Ξ :=
      Real.logb_mul (by linarith) hΞ0.ne'
    have h3 : Real.logb 2 Ξ ≤ Real.logb 2 (1 / ε ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) hΞ0 hΞ
    have h4 : Real.logb 2 (1 / ε ^ 2) = 2 * Real.logb 2 (1 / ε) := by
      rw [show (1 / ε ^ 2) = (1 / ε) ^ 2 by rw [div_pow, one_pow], Real.logb_pow]
      push_cast; ring
    linarith

lemma cover_ge_one (dA1 dB ε t : ℝ) (htpos : 0 < t) (ht1 : 1 ≤ t) (hdA1 : 1 ≤ dA1) (hdB : 1 ≤ dB)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ (dA1 * dB) * dB * min ((dB / ((dA1 * dB) * ε ^ 2)) ^ (1 / t)) 1 := by
  set Ξ := dB / ((dA1 * dB) * ε ^ 2) with hΞ
  have hΞpos : 0 < Ξ := by positivity
  rcases le_total 1 Ξ with h1 | h1
  · rw [min_eq_right (Real.one_le_rpow h1 (by positivity)), mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdA1 hdB) hdB
  · have hle : Ξ ≤ Ξ ^ (1 / t) := by
      calc Ξ = Ξ ^ (1 : ℝ) := (Real.rpow_one Ξ).symm
        _ ≤ Ξ ^ (1 / t) := Real.rpow_le_rpow_of_exponent_ge hΞpos h1
            (by rw [div_le_one htpos]; exact ht1)
    rw [min_eq_left (Real.rpow_le_one hΞpos.le h1 (by positivity))]
    have h2 : (dA1 * dB) * dB * Ξ = dB ^ 2 / ε ^ 2 := by
      rw [hΞ]; field_simp
    have h3 : 1 ≤ dB ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    calc (1 : ℝ) ≤ dB ^ 2 / ε ^ 2 := h3
      _ = (dA1 * dB) * dB * Ξ := h2.symm
      _ ≤ (dA1 * dB) * dB * Ξ ^ (1 / t) := mul_le_mul_of_nonneg_left hle (by positivity)

end AncAux

theorem solution (t : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ K c₃ C C' : ℝ, 0 < K ∧ 0 < c₃ ∧ 0 < C ∧ 0 < C' ∧
      ∀ (nA1 nB na : ℕ) (ρ : OpAB nA1 nB) (φ : Fin (2 ^ na) → ℂ) (ε : ℝ)
        (μH ν : Measure (U (dimA (nA1 + na) nB))) [IsProbabilityMeasure ν] (NM : ℕ),
        IsDensity ρ → star φ ⬝ᵥ φ = 1 → 0 < ε → ε < 1 →
        let Ξ₂ : ℝ := (2 ^ nB : ℝ) / ((dimA nA1 nB : ℝ) * ε ^ 2)
        na = ⌈Real.logb 2 (K * Ξ₂)⌉₊ →
        IsHaarProb μH → IsExactDesign μH ν (2 * t) →
        let Ξt : ℝ := (2 ^ nB : ℝ) / ((dimA (nA1 + na) nB : ℝ) * ε ^ 2)
        c₃ * (dimA (nA1 + na) nB : ℝ) * (2 ^ nB : ℝ) * min (Ξt ^ (1 / (t : ℝ))) 1 ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
            ptmeLaw ν (ptAncExtend ρ (vecMulVec φ (star φ))) 1 NM
              {ω | ∀ k ∈ Finset.Icc 2 t, |pPTHat ω k - ptMoment ρ k| ≤ ε} ∧
          (∀ k : ℕ, 1 ≤ k → ptMoment (ptAncExtend ρ (vecMulVec φ (star φ))) k = ptMoment ρ k) ∧
          (na : ℝ) ≤ 2 * Real.logb 2 (1 / ε) + C ∧
          (⌈c₃ * (dimA (nA1 + na) nB : ℝ) * (2 ^ nB : ℝ) * min (Ξt ^ (1 / (t : ℝ))) 1⌉₊ : ℝ) ≤
            C' * (max 1 Ξ₂ * ((dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1)) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, h4⟩ := QNonlinSingle.theorem_4 t ht δ hδ0 hδ1
  set K : ℝ := max (max c₁ c₂) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKc₁ : c₁ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKc₂ : c₂ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlK : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK1
  refine ⟨K, c₃, Real.logb 2 K + 1, 2 * c₃ * K + 1, by linarith, hc₃, by linarith,
    by positivity, ?_⟩
  intro nA1 nB na ρ φ ε μH ν _ NM hρ hφ hε0 hε1 Ξ₂ hna hH hν Ξt hNM
  have htpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hdA1 : (1:ℝ) ≤ 2 ^ nA1 := one_le_pow₀ (by norm_num)
  have hdB : (1:ℝ) ≤ 2 ^ nB := one_le_pow₀ (by norm_num)
  have hdA : ((dimA nA1 nB : ℕ) : ℝ) = 2 ^ nA1 * 2 ^ nB := by simp [dimA]
  set N : ℝ := (2:ℝ) ^ na with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hdAt : ((dimA (nA1 + na) nB : ℕ) : ℝ) = N * (2 ^ nA1 * 2 ^ nB) := by
    simp [dimA, pow_add, hN]; ring
  have hΞ₂ : Ξ₂ = 1 / (2 ^ nA1 * ε ^ 2) := by
    simp only [Ξ₂]; rw [hdA]; field_simp
  have hΞpos : 0 < Ξ₂ := by rw [hΞ₂]; positivity
  have hNge : K * Ξ₂ ≤ N := by rw [hN, hna]; exact AncAux.two_pow_ge _ (by positivity)
  have hNle : N ≤ max 1 (2 * (K * Ξ₂)) := by rw [hN, hna]; exact AncAux.two_pow_le _ (by positivity)
  have hΞt : Ξt = Ξ₂ / N := by
    simp only [Ξt, Ξ₂]; rw [hdAt, hdA]; field_simp
  have hmom := fun k (hk : 1 ≤ k) => AncAux.ptMoment_ext ρ φ hφ k hk
  refine ⟨?_, fun k hk => hmom k hk, ?_, ?_⟩
  · have hdens := AncAux.density_ext ρ hρ φ hφ
    have hc₁' : c₁ ≤ ((dimA (nA1 + na) nB : ℕ) : ℝ) * ε := by
      rw [hdAt]
      have e1 : K * Ξ₂ * (2 ^ nA1 * 2 ^ nB) * ε = K * 2 ^ nB / ε := by
        rw [hΞ₂]; field_simp
      have h2 : K ≤ K * 2 ^ nB / ε := by
        rw [le_div_iff₀ hε0]; nlinarith
      calc c₁ ≤ K := hKc₁
        _ ≤ K * Ξ₂ * (2 ^ nA1 * 2 ^ nB) * ε := by rw [e1]; exact h2
        _ ≤ N * (2 ^ nA1 * 2 ^ nB) * ε := by
            apply mul_le_mul_of_nonneg_right _ hε0.le
            exact mul_le_mul_of_nonneg_right hNge (by positivity)
    have hle : c₂ * Ξt ≤ 1 := by
      rw [hΞt]
      have : Ξ₂ / N ≤ 1 / K := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc c₂ * (Ξ₂ / N) ≤ K * (1 / K) := mul_le_mul hKc₂ this (by positivity) (by positivity)
        _ = 1 := by field_simp
    have hNU : (1 : ℕ) = ⌈max 1 (c₂ * ((2 ^ nB : ℝ) / (((dimA (nA1 + na) nB : ℕ) : ℝ) * ε ^ 2)))⌉₊ := by
      have hle' : c₂ * ((2 ^ nB : ℝ) / (((dimA (nA1 + na) nB : ℕ) : ℝ) * ε ^ 2)) ≤ 1 := hle
      rw [max_eq_left hle']; simp
    have key := h4 (nA1 + na) nB (ptAncExtend ρ (vecMulVec φ (star φ))) ε μH ν 1 NM hdens hε0
      hε1 hc₁' hH hν hNU hNM
    refine le_trans key (le_of_eq ?_)
    congr 1
    ext ω
    simp only [Set.mem_setOf_eq]
    refine forall₂_congr (fun k hk => ?_)
    rw [hmom k (by have := (Finset.mem_Icc.mp hk).1; omega)]
  · rw [hna]
    have hΞle : Ξ₂ ≤ 1 / ε ^ 2 := by
      rw [hΞ₂]; apply one_div_le_one_div_of_le (by positivity); nlinarith
    exact AncAux.na_le K Ξ₂ ε hK1 hΞpos hε0 hε1 hΞle
  · set X := c₃ * ((dimA (nA1 + na) nB : ℕ) : ℝ) * (2 ^ nB : ℝ) * min (Ξt ^ (1 / (t : ℝ))) 1 with hX
    set Y := ((dimA nA1 nB : ℕ) : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1 with hY
    have hY1 : 1 ≤ Y := by
      have := AncAux.cover_ge_one (2 ^ nA1) (2 ^ nB) ε t htpos ht1 hdA1 hdB hε0 hε1
      rw [hY, hdA]
      have hΞeq : Ξ₂ = (2 ^ nB : ℝ) / ((2 ^ nA1 * 2 ^ nB) * ε ^ 2) := by
        simp only [Ξ₂]; rw [hdA]
      rw [hΞeq]; exact this
    have hR1 : 1 ≤ max 1 Ξ₂ * Y := by
      calc (1:ℝ) = 1 * 1 := by ring
        _ ≤ max 1 Ξ₂ * Y := mul_le_mul (le_max_left _ _) hY1 zero_le_one (by positivity)
    have hX0 : 0 ≤ X := by
      rw [hX]
      have : 0 ≤ min (Ξt ^ (1 / (t : ℝ))) 1 :=
        le_min (Real.rpow_nonneg (by rw [hΞt]; positivity) _) zero_le_one
      positivity
    have hmin : min (Ξt ^ (1 / (t : ℝ))) 1 ≤ min (Ξ₂ ^ (1 / (t : ℝ))) 1 := by
      apply min_le_min_right
      apply Real.rpow_le_rpow (by rw [hΞt]; positivity) _ (by positivity)
      rw [hΞt]; exact div_le_self hΞpos.le hN1
    have hNK : N ≤ 2 * K * max 1 Ξ₂ := by
      refine le_trans hNle (max_le ?_ ?_)
      · nlinarith [le_max_left 1 Ξ₂]
      · have := le_max_right 1 Ξ₂
        nlinarith
    have hXle : X ≤ 2 * c₃ * K * (max 1 Ξ₂ * Y) := by
      rw [hX, hdAt, hY, hdA]
      have h0 : 0 ≤ min (Ξ₂ ^ (1 / (t : ℝ))) 1 :=
        le_min (Real.rpow_nonneg hΞpos.le _) zero_le_one
      calc c₃ * (N * (2 ^ nA1 * 2 ^ nB)) * 2 ^ nB * min (Ξt ^ (1 / (t : ℝ))) 1
          ≤ c₃ * (N * (2 ^ nA1 * 2 ^ nB)) * 2 ^ nB * min (Ξ₂ ^ (1 / (t : ℝ))) 1 :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = c₃ * N * ((2 ^ nA1 * 2 ^ nB) * 2 ^ nB * min (Ξ₂ ^ (1 / (t : ℝ))) 1) := by ring
        _ ≤ c₃ * (2 * K * max 1 Ξ₂) * ((2 ^ nA1 * 2 ^ nB) * 2 ^ nB * min (Ξ₂ ^ (1 / (t : ℝ))) 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hNK hc₃.le
        _ = 2 * c₃ * K * (max 1 Ξ₂ * ((2 ^ nA1 * 2 ^ nB) * 2 ^ nB * min (Ξ₂ ^ (1 / (t : ℝ))) 1)) := by
            ring
    have hceil : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0).le
    calc (⌈X⌉₊ : ℝ) ≤ X + 1 := hceil
      _ ≤ 2 * c₃ * K * (max 1 Ξ₂ * Y) + max 1 Ξ₂ * Y := by linarith
      _ = (2 * c₃ * K + 1) * (max 1 Ξ₂ * Y) := by ring
