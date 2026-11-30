-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:48:43.571457+00:00
-- url     : https://prove2.me/submissions/72bcc8b0-559e-49d0-8d33-652c71ead5f0

import Mathlib
import Theorems.hex_57.hex_a2.Thm_STOC2027BoolCSP_Approximation_lemma_5_1
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP

open MeasureTheory ProbabilityTheory Matrix WithLp Complex
open scoped RealInnerProductSpace

private theorem map_stdGaussian_mulVec {κ μι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μι] [DecidableEq μι]
    (A : Matrix μι κ ℝ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun x => toLp 2 (A *ᵥ ofLp x)) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ κ => toLp 2 (A *ᵥ ofLp x)) := by
    have : (fun x : EuclideanSpace ℝ κ => toLp 2 (A *ᵥ ofLp x)) =
        Matrix.toEuclideanLin A := by
      ext x; simp [Matrix.toEuclideanLin]
    rw [this]
    exact (LinearMap.continuous_of_finiteDimensional _).measurable
  have hPSD : (A * Aᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian hPSD, charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop)]
  have hin : ∀ x : EuclideanSpace ℝ κ,
      ⟪toLp 2 (A *ᵥ ofLp x), t⟫ = ⟪x, toLp 2 (Aᵀ *ᵥ ofLp t)⟫ := by
    intro x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp_rw [hin]
  rw [← charFun_apply, charFun_stdGaussian]
  congr 1
  rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [inner_zero_right, ofReal_zero, zero_mul, zero_sub]
  have : ∑ i, (Aᵀ *ᵥ ofLp t) i ^ 2 = ofLp t ⬝ᵥ (A * Aᵀ) *ᵥ ofLp t := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct]
    simp [sq]
  rw [neg_div, this]

private theorem mvg_map_neg {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) R).map (fun x => -x) =
      multivariateGaussian 0 R := by
  have h : (fun x : EuclideanSpace ℝ (Fin m) => -x) = fun x => (-1 : ℝ) • x := by
    funext x; simp
  apply Measure.ext_of_charFun
  funext t
  rw [h, charFun_map_smul, charFun_multivariateGaussian hR, charFun_multivariateGaussian hR]
  congr 1
  simp [Matrix.mulVec_neg]

private theorem measurableSet_pos {m : ℕ} :
    MeasurableSet {y : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < y i} := by
  have : {y : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < y i} = ⋂ i, {y | 0 < y i} := by
    ext y; simp
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable)

private theorem measurableSet_neg' {m : ℕ} :
    MeasurableSet {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i < 0} := by
  have : {y : EuclideanSpace ℝ (Fin m) | ∀ i, y i < 0} = ⋂ i, {y | y i < 0} := by
    ext y; simp
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable) measurable_const

/-- The open orthant has the same Gaussian mass as the closed one (coordinate hyperplanes are
null because every coordinate is standard normal). -/
private theorem orthantProb_le_pos {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (hdiag : ∀ i, R i i = 1) :
    STOC2027BoolCSP.Approximation.orthantProb R ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) R).real
        {y | ∀ i, 0 < y i} := by
  set N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) R
  have hnull : ∀ i, N {y : EuclideanSpace ℝ (Fin m) | y i = 0} = 0 := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hR (i := i)
    have : {y : EuclideanSpace ℝ (Fin m) | y i = 0} = (fun x => x i) ⁻¹' {0} := rfl
    rw [this, hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet, hdiag i]
    haveI := nullSingletonClass_gaussianReal (μ := ((0 : EuclideanSpace ℝ (Fin m)) i))
      (v := (1 : ℝ).toNNReal) (by simp)
    exact measure_singleton _
  have hsub : {y : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ y i} ⊆
      {y | ∀ i, 0 < y i} ∪ ⋃ i, {y | y i = 0} := by
    intro y hy
    by_cases h : ∀ i, 0 < y i
    · exact Or.inl h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨i, le_antisymm hi (hy i)⟩)
  have hU : N.real (⋃ i, {y : EuclideanSpace ℝ (Fin m) | y i = 0}) = 0 := by
    rw [measureReal_def, measure_iUnion_null hnull]; rfl
  calc STOC2027BoolCSP.Approximation.orthantProb R
      = N.real {y | ∀ i, 0 ≤ y i} := rfl
    _ ≤ N.real ({y | ∀ i, 0 < y i} ∪ ⋃ i, {y | y i = 0}) := measureReal_mono hsub
    _ ≤ N.real {y | ∀ i, 0 < y i} + N.real (⋃ i, {y : EuclideanSpace ℝ (Fin m) | y i = 0}) :=
        measureReal_union_le _ _
    _ = N.real {y | ∀ i, 0 < y i} := by rw [hU, add_zero]

private theorem neg_orthant_eq {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) R).real {y | ∀ i, y i < 0} =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) R).real {y | ∀ i, 0 < y i} := by
  conv_rhs => rw [← mvg_map_neg R hR]
  rw [map_measureReal_apply (by fun_prop) measurableSet_pos]
  congr 1
  ext y; simp

open STOC2027BoolCSP.Approximation

namespace Lem61

variable {k : ℕ} (C : ConjInstance k) {ι : Type} [Fintype ι] (v : Idx C.n C.M → ι → ℝ)
  (c : Fin C.M)

noncomputable def σv (l : Fin k) : ℝ := sgnOf ((C.clause c).sign l)

noncomputable def Wv : Fin (k + 1) → ι → ℝ :=
  Fin.cases (v eIdx) (fun l => σv C c l • v (dIdx ((C.clause c).vars l)))

def posv : Fin (k + 1) → Fin (C.n + 1) := Fin.cases 0 (fun l => ((C.clause c).vars l).succ)

noncomputable def sgv : Fin (k + 1) → ℝ := Fin.cases 1 (σv C c)

noncomputable def Av : Matrix (Fin (k + 1)) (ι ⊕ Fin (C.n + 1)) ℝ := fun j =>
  Sum.elim (fun a => Real.sqrt (ConjInstance.roundDelta k) * Wv C v c j a)
    (fun b => if b = posv C c j then Real.sqrt (1 - ConjInstance.roundDelta k) * sgv C c j else 0)

theorem sgnOf_mul_self (b : Bool) : sgnOf b * sgnOf b = 1 := by
  cases b <;> simp [sgnOf]

theorem sgv_mul_self (j : Fin (k + 1)) : sgv C c j * sgv C c j = 1 := by
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [sgv]
  · simp [sgv, σv, sgnOf_mul_self]

theorem posv_injective : Function.Injective (posv C c) := by
  intro j j' h
  cases j using Fin.cases <;> cases j' using Fin.cases <;> simp [posv] at h ⊢
  · exact absurd h.symm (Fin.succ_ne_zero _)
  · exact (C.clause c).vars_inj h

theorem Av_mul_transpose (hδ0 : 0 ≤ ConjInstance.roundDelta k)
    (hδ1 : ConjInstance.roundDelta k ≤ 1) (j j' : Fin (k + 1)) :
    (Av C v c * (Av C v c)ᵀ) j j' =
      ConjInstance.roundDelta k * (Wv C v c j ⬝ᵥ Wv C v c j') +
        (1 - ConjInstance.roundDelta k) * (if j = j' then 1 else 0) := by
  set δ := ConjInstance.roundDelta k
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, Av, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Real.mul_self_sqrt hδ0
    calc √δ * Wv C v c j a * (√δ * Wv C v c j' a)
        = (√δ * √δ) * (Wv C v c j a * Wv C v c j' a) := by ring
      _ = _ := by rw [this]
  · have h1 := Real.mul_self_sqrt (sub_nonneg.2 hδ1)
    by_cases hjj : j = j'
    · subst hjj
      simp only [mul_ite, ite_mul, zero_mul, mul_zero, if_true]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      calc √(1 - δ) * sgv C c j * (√(1 - δ) * sgv C c j)
          = (√(1 - δ) * √(1 - δ)) * (sgv C c j * sgv C c j) := by ring
        _ = 1 - δ := by rw [h1, sgv_mul_self, mul_one]
        _ = (1 - δ) * 1 := (mul_one _).symm
    · have hp : posv C c j ≠ posv C c j' := fun h => hjj (posv_injective C c h)
      rw [if_neg hjj, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = posv C c j
      · simp [hb, hp]
      · rw [if_neg hb, zero_mul]

noncomputable def S0 (ω : (ι → ℝ) × (Fin (C.n + 1) → ℝ)) : ℝ :=
  Real.sqrt (ConjInstance.roundDelta k) * (ω.1 ⬝ᵥ v eIdx) +
    Real.sqrt (1 - ConjInstance.roundDelta k) * ω.2 0

noncomputable def Si (i : Fin C.n) (ω : (ι → ℝ) × (Fin (C.n + 1) → ℝ)) : ℝ :=
  Real.sqrt (ConjInstance.roundDelta k) * (ω.1 ⬝ᵥ v (dIdx i)) +
    Real.sqrt (1 - ConjInstance.roundDelta k) * ω.2 i.succ

theorem roundAssign_eq (ω : (ι → ℝ) × (Fin (C.n + 1) → ℝ)) (i : Fin C.n) :
    C.roundAssign v ω i = (ConjInstance.signB (Si C v i ω) == ConjInstance.signB (S0 C v ω)) :=
  rfl

theorem Av_mulVec_apply (ω : (ι → ℝ) × (Fin (C.n + 1) → ℝ)) (j : Fin (k + 1)) :
    (Av C v c *ᵥ Sum.elim ω.1 ω.2) j =
      Real.sqrt (ConjInstance.roundDelta k) * (Wv C v c j ⬝ᵥ ω.1) +
        Real.sqrt (1 - ConjInstance.roundDelta k) * sgv C c j * ω.2 (posv C c j) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Av, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, dotProduct, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

theorem Av_mulVec_zero (ω : (ι → ℝ) × (Fin (C.n + 1) → ℝ)) :
    (Av C v c *ᵥ Sum.elim ω.1 ω.2) 0 = S0 C v ω := by
  rw [Av_mulVec_apply]
  simp [Wv, sgv, posv, S0, dotProduct_comm]

theorem Av_mulVec_succ (ω : (ι → ℝ) × (Fin (C.n + 1) → ℝ)) (l : Fin k) :
    (Av C v c *ᵥ Sum.elim ω.1 ω.2) l.succ = σv C c l * Si C v ((C.clause c).vars l) ω := by
  rw [Av_mulVec_apply]
  simp only [Wv, sgv, posv, Fin.cases_succ, Si]
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (v _) ω.1]
  ring

theorem centering_posSemidef (m : ℕ) (hm : 0 < m) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) - (1 / (m : ℝ)) • onesMat m).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [onesMat, Matrix.one_apply, eq_comm]
  · have hJ : onesMat m *ᵥ x = fun _ => ∑ i, x i := by
      ext i; simp [onesMat, Matrix.mulVec, dotProduct]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hJ]
    simp only [star_trivial, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : x ⬝ᵥ (fun _ => ∑ i, x i) = (∑ i, x i) ^ 2 := by
      simp [dotProduct, ← Finset.sum_mul, sq]
    have h2 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    rw [h1, h2]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := x)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [sub_nonneg, one_div, inv_mul_le_iff₀ hmpos]
    exact hcs

variable {C v c} in
theorem Wv_dot_self (hv : C.VecFeasible v) (j : Fin (k + 1)) : Wv C v c j ⬝ᵥ Wv C v c j = 1 := by
  cases j using Fin.cases with
  | zero => simpa [Wv] using hv.1
  | succ l =>
    simp only [Wv, Fin.cases_succ, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hv.2.1, ← mul_assoc, σv, sgnOf_mul_self, one_mul]

variable {C v c} in
theorem Wv_dot_z (hv : C.VecFeasible v) (j : Fin (k + 1)) :
    Wv C v c j ⬝ᵥ v (zIdx c) = v (zIdx c) ⬝ᵥ v (zIdx c) := by
  cases j using Fin.cases with
  | zero => simpa [Wv] using (hv.2.2.1 c).symm
  | succ l =>
    simp only [Wv, Fin.cases_succ, smul_dotProduct, smul_eq_mul]
    exact hv.2.2.2 c l

noncomputable def Um : Matrix (Fin (k + 1)) ι ℝ := fun j a => Wv C v c j a - v (zIdx c) a

noncomputable def Wm : Matrix (Fin (k + 1)) ι ℝ := fun j a => Wv C v c j a

variable {C v c} in
theorem R_decomp (hv : C.VecFeasible v) (hδ0 : 0 ≤ ConjInstance.roundDelta k)
    (hδ1 : ConjInstance.roundDelta k ≤ 1) :
    Av C v c * (Av C v c)ᵀ -
        (ConjInstance.roundDelta k * (v (zIdx c) ⬝ᵥ v (zIdx c)) +
          (1 - ConjInstance.roundDelta k) / ((k + 1 : ℕ) : ℝ)) • onesMat (k + 1) =
      ConjInstance.roundDelta k • (Um C v c * (Um C v c)ᵀ) +
        (1 - ConjInstance.roundDelta k) •
          ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) - (1 / ((k + 1 : ℕ) : ℝ)) • onesMat (k + 1)) := by
  ext j j'
  have hU : (Um C v c * (Um C v c)ᵀ) j j' =
      Wv C v c j ⬝ᵥ Wv C v c j' - v (zIdx c) ⬝ᵥ v (zIdx c) := by
    rw [Matrix.mul_apply]
    have : ∑ a, Um C v c j a * (Um C v c)ᵀ a j' =
        (Wv C v c j - v (zIdx c)) ⬝ᵥ (Wv C v c j' - v (zIdx c)) := by
      simp [Um, dotProduct]
    rw [this, sub_dotProduct, dotProduct_sub, dotProduct_sub, Wv_dot_z hv,
      dotProduct_comm (v (zIdx c)) (Wv C v c j'), Wv_dot_z hv]
    ring
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU,
    Av_mul_transpose C v c hδ0 hδ1, onesMat, Matrix.of_apply, Matrix.one_apply]
  ring

variable {C v c} in
theorem R_eq (hδ0 : 0 ≤ ConjInstance.roundDelta k) (hδ1 : ConjInstance.roundDelta k ≤ 1) :
    Av C v c * (Av C v c)ᵀ =
      ConjInstance.roundDelta k • (Wm C v c * (Wm C v c)ᵀ) +
        (1 - ConjInstance.roundDelta k) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) := by
  ext j j'
  rw [Av_mul_transpose C v c hδ0 hδ1]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Wm, dotProduct]

end Lem61

open Lem61 in
theorem solution (k : ℕ) (hk : 5 ≤ k) (C : ConjInstance k) (ι : Type) [Fintype ι]
    (v : Idx C.n C.M → ι → ℝ) (hv : C.VecFeasible v) (c : Fin C.M) :
    alpha k * (v (zIdx c) ⬝ᵥ v (zIdx c)) ≤ C.clauseProb v c := by
  classical
  set δ := ConjInstance.roundDelta k with hδdef
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ0 : 0 < δ := div_pos Real.pi_pos hk1
  have hδ1 : δ < 1 := by
    rw [hδdef, ConjInstance.roundDelta, div_lt_one hk1]; linarith [Real.pi_lt_four]
  set q := v (zIdx c) ⬝ᵥ v (zIdx c) with hqdef
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hq1 : q ≤ 1 := by
    have h : 0 ≤ (v (zIdx c) - q • v eIdx) ⬝ᵥ (v (zIdx c) - q • v eIdx) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hez : v eIdx ⬝ᵥ v (zIdx c) = q := (hv.2.2.1 c).symm
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, dotProduct_comm (v (zIdx c)) (v eIdx), hez, hv.1,
      ← hqdef] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  set A := Av C v c with hAdef
  set R := A * Aᵀ with hRdef
  have hRpsd : R.PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose A
  have hRdiag : ∀ i, R i i = 1 := by
    intro i
    rw [hRdef, hAdef, Av_mul_transpose C v c hδ0.le hδ1.le, Wv_dot_self hv, if_pos rfl]
    ring
  have hRpd : R.PosDef := by
    rw [hRdef, hAdef, R_eq hδ0.le hδ1.le]
    have hW : (Wm C v c * (Wm C v c)ᵀ).PosSemidef := by
      simpa using Matrix.posSemidef_self_mul_conjTranspose (Wm C v c)
    refine Matrix.PosDef.posSemidef_add ?_ ?_
    · exact hW.smul hδ0.le
    · exact Matrix.PosDef.one.smul (sub_pos.2 hδ1)
  have hRJ : (R - (Real.pi / ((k + 1 : ℕ) : ℝ) * q +
      (1 - Real.pi / ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) • onesMat (k + 1)).PosSemidef := by
    have hη : Real.pi / ((k + 1 : ℕ) : ℝ) * q +
        (1 - Real.pi / ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) =
        δ * q + (1 - δ) / ((k + 1 : ℕ) : ℝ) := by
      rw [hδdef, ConjInstance.roundDelta, hcast]
    rw [hη, hRdef, hAdef, R_decomp hv hδ0.le hδ1.le]
    refine Matrix.PosSemidef.add ?_ ?_
    · have hU : (Um C v c * (Um C v c)ᵀ).PosSemidef := by
        simpa using Matrix.posSemidef_self_mul_conjTranspose (Um C v c)
      exact hU.smul hδ0.le
    · exact (centering_posSemidef (k + 1) (by omega)).smul (sub_pos.2 hδ1).le
  have h51 := STOC2027BoolCSP.Approximation.lemma_5_1 (k + 1) (by omega) q hq0 hq1 R hRpd
    hRdiag hRJ
  -- the probability part
  set N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (k + 1))) R with hNdef
  set Pos := {y : EuclideanSpace ℝ (Fin (k + 1)) | ∀ i, 0 < y i} with hPos
  set Neg := {y : EuclideanSpace ℝ (Fin (k + 1)) | ∀ i, y i < 0} with hNeg
  let Yf : (ι → ℝ) × (Fin (C.n + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun ω => toLp 2 (A *ᵥ Sum.elim ω.1 ω.2)
  have hYf : ∀ ω j, (Yf ω) j = (A *ᵥ Sum.elim ω.1 ω.2) j := fun _ _ => rfl
  have hsub : Yf ⁻¹' (Pos ∪ Neg) ⊆
      {ω | ∀ j, C.roundAssign v ω ((C.clause c).vars j) = (C.clause c).sign j} := by
    intro ω hω j
    rw [roundAssign_eq]
    have h0 := Av_mulVec_zero C v c ω
    have hl := Av_mulVec_succ C v c ω j
    rcases hω with hP | hN
    · have a0 : 0 < S0 C v ω := by rw [← h0]; exact hP 0
      have al : 0 < σv C c j * Si C v ((C.clause c).vars j) ω := by rw [← hl]; exact hP j.succ
      have hs0 : ConjInstance.signB (S0 C v ω) = true := by simp [ConjInstance.signB, a0.le]
      rw [hs0]
      cases hsg : (C.clause c).sign j
      · simp only [σv, hsg, sgnOf] at al
        have : Si C v ((C.clause c).vars j) ω < 0 := by simp at al; linarith
        simp [ConjInstance.signB, this]
      · simp only [σv, hsg, sgnOf] at al
        have : 0 < Si C v ((C.clause c).vars j) ω := by simpa using al
        simp [ConjInstance.signB, this.le]
    · have a0 : S0 C v ω < 0 := by rw [← h0]; exact hN 0
      have al : σv C c j * Si C v ((C.clause c).vars j) ω < 0 := by rw [← hl]; exact hN j.succ
      have hs0 : ConjInstance.signB (S0 C v ω) = false := by simp [ConjInstance.signB, a0]
      rw [hs0]
      cases hsg : (C.clause c).sign j
      · simp only [σv, hsg, sgnOf] at al
        have : 0 < Si C v ((C.clause c).vars j) ω := by simp at al; linarith
        simp [ConjInstance.signB, this.le]
      · simp only [σv, hsg, sgnOf] at al
        have : Si C v ((C.clause c).vars j) ω < 0 := by simpa using al
        simp [ConjInstance.signB, this]
  have hPosm : MeasurableSet Pos := measurableSet_pos
  have hNegm : MeasurableSet Neg := measurableSet_neg'
  have hlaw : (ConjInstance.roundMeasure ι C.n).real (Yf ⁻¹' (Pos ∪ Neg)) = N.real (Pos ∪ Neg) := by
    let Ψ : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) ≃ᵐ (ι → ℝ) × (Fin (C.n + 1) → ℝ) :=
      (MeasurableEquiv.toLp 2 (ι ⊕ Fin (C.n + 1) → ℝ)).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ Fin (C.n + 1) => ℝ))
    have hround : ConjInstance.roundMeasure ι C.n =
        (stdGaussian (EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)))).map Ψ := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map Ψ.measurable (WithLp.measurable_toLp _ _)]
      have hc : (Ψ ∘ toLp 2) = MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ Fin (C.n + 1) => ℝ) := by
        funext x; rfl
      rw [hc, (measurePreserving_sumPiEquivProdPi
        (fun _ : ι ⊕ Fin (C.n + 1) => gaussianReal 0 1)).map_eq]
      rfl
    have hpre : Ψ ⁻¹' (Yf ⁻¹' (Pos ∪ Neg)) =
        (fun x : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) => toLp 2 (A *ᵥ ofLp x)) ⁻¹' (Pos ∪ Neg) := by
      ext x
      have : Sum.elim (Ψ x).1 (Ψ x).2 = ofLp x := by
        funext y; cases y <;> rfl
      simp only [Set.mem_preimage, Yf, this]
    have hhm : Measurable
        (fun x : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) => toLp 2 (A *ᵥ ofLp x)) := by
      have : (fun x : EuclideanSpace ℝ (ι ⊕ Fin (C.n + 1)) => toLp 2 (A *ᵥ ofLp x)) =
          Matrix.toEuclideanLin A := by
        ext x; simp [Matrix.toEuclideanLin]
      rw [this]
      exact (LinearMap.continuous_of_finiteDimensional _).measurable
    rw [hround, measureReal_def, MeasurableEquiv.map_apply, hpre, ← measureReal_def,
      ← map_measureReal_apply hhm (hPosm.union hNegm), map_stdGaussian_mulVec]
  have hdisj : Disjoint Pos Neg := by
    rw [Set.disjoint_left]
    intro y hp hn
    exact lt_asymm (hp 0) (hn 0)
  have hfinal : 2 * orthantProb R ≤ C.clauseProb v c := by
    calc 2 * orthantProb R ≤ 2 * N.real Pos := by
          have := orthantProb_le_pos R hRpsd hRdiag
          linarith
      _ = N.real Pos + N.real Neg := by rw [neg_orthant_eq R hRpsd]; ring
      _ = N.real (Pos ∪ Neg) := (measureReal_union hdisj hNegm).symm
      _ = (ConjInstance.roundMeasure ι C.n).real (Yf ⁻¹' (Pos ∪ Neg)) := hlaw.symm
      _ ≤ C.clauseProb v c := by
          haveI : IsProbabilityMeasure (ConjInstance.roundMeasure ι C.n) := by
            unfold ConjInstance.roundMeasure; infer_instance
          exact measureReal_mono hsub (measure_ne_top _ _)
  have halpha : alpha k * q = 2 * (((k + 1 : ℕ) : ℝ) * q / 2 ^ (k + 1)) := by
    rw [alpha, hcast, pow_succ]
    field_simp
  rw [halpha]
  linarith
