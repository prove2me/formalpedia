-- Prove2me | solution 1 for HKOT23.probability_ensembles_tpe_born_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-27T23:52:53.796722+00:00
-- url     : https://prove2.me/submissions/a6d84f35-487d-40cd-991b-5ada835239f9

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
set_option autoImplicit false
namespace HKOT23


theorem born_weight_expansion {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    (Complex.normSq (V.conjTranspose.mulVec u.ofLp j) : ℂ) =
      ∑ a, ∑ b, (star (u.ofLp a)*u.ofLp b)*columnProjector V j a b := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, map_sum,
    star_mul, star_star, columnProjector, Matrix.vecMulVec]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [map_mul, starRingEnd_apply, star_star, Matrix.of_apply]
  ring

theorem born_monomial_expansion {d k : ℕ}
    (V : Matrix (Fin d) (Fin d) ℂ) (u : EuclideanSpace ℂ (Fin d))
    (j : Fin d) (rows cols : Fin k → Fin d) :
    (Complex.normSq (V.conjTranspose.mulVec u.ofLp j) : ℂ)*
      columnMonomial V j rows cols =
    ∑ a, ∑ b, (star (u.ofLp a)*u.ofLp b)*
      columnMonomial V j (Fin.cons a rows) (Fin.cons b cols) := by
  rw [born_weight_expansion, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [columnMonomial,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring




theorem tpeColumnInput_norm_sq (d k : ℕ) : ‖tpeColumnInput d k‖^2=(d:ℝ) := by
  classical
  have hi : Function.Injective (fun j : Fin d =>
      (((j,j),((fun _ : Fin k => j),(fun _ : Fin k => j))) : MomentIndex d k)) := by
    intro a b h
    exact congrArg (fun z : MomentIndex d k => z.1.1) h
  have ho := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := MomentIndex d k)).comp _ hi
  have he := orthonormal_iff_ite.mp ho
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [tpeColumnInput, sum_inner, inner_sum]
  simp only [Function.comp_apply] at he
  simp [he]

theorem tpeBornTest_norm_sq {d k : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (rows cols : Fin k → Fin d) : ‖tpeBornTest u rows cols‖^2=1 := by
  classical
  have hs : (∑ i, ‖u.ofLp i‖^2)=1 := by
    simpa only [hu,one_pow] using (EuclideanSpace.norm_sq_eq u).symm
  rw [EuclideanSpace.norm_sq_eq]
  simp only [tpeBornTest,WithLp.ofLp_toLp]
  rw [Fintype.sum_prod_type]
  simp only [apply_ite norm, norm_zero, ite_pow, zero_pow (by omega : 2 ≠ 0),
    Finset.sum_ite_eq',Finset.mem_univ,if_true,norm_mul,norm_star,mul_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,hs,mul_one]
  exact hs

/-- Hilbert-Schmidt contraction in HKOT23 after Eq. (111), using precisely
BHH16's operator-norm TPE convention. -/
theorem tpe_born_contraction {d k : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (T H : EuclideanSpace ℂ (MomentIndex d k) →L[ℂ]
      EuclideanSpace ℂ (MomentIndex d k)) (lam : ℝ) (hlam : ‖T-H‖ ≤ lam) :
    ‖inner ℂ (tpeBornTest u rows cols) ((T-H) (tpeColumnInput d k))‖ ≤
      Real.sqrt d*lam := by
  have hX : ‖tpeColumnInput d k‖=Real.sqrt d := by
    rw [← Real.sqrt_sq (norm_nonneg _),tpeColumnInput_norm_sq]
  have hY : ‖tpeBornTest u rows cols‖=1 := by
    have hs := tpeBornTest_norm_sq u hu rows cols
    nlinarith [norm_nonneg (tpeBornTest u rows cols)]
  calc
    _ ≤ ‖tpeBornTest u rows cols‖*‖(T-H) (tpeColumnInput d k)‖ := norm_inner_le_norm _ _
    _ ≤ 1*(‖T-H‖*Real.sqrt d) := by
      rw [hY]
      have he := (T-H).le_opNorm (tpeColumnInput d k)
      simpa only [hX,one_mul] using he
    _ ≤ Real.sqrt d*lam := by nlinarith [Real.sqrt_nonneg (d:ℝ)]

set_option backward.isDefEq.respectTransparency false in
/-- Exact tensor contraction for the Born-weighted integrand in Eq. (111).
This is an identity for each V, before taking either ensemble average. -/
theorem tpe_born_integrand {d k : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) :
    inner ℂ (tpeBornTest u rows cols)
      ((Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
        (tpeMomentMatrix (k := k) V) (tpeColumnInput d k)) =
      ∑ j, (Complex.normSq (V.conjTranspose.mulVec u.ofLp j) : ℂ)*
        columnMonomial V j rows cols := by
  classical
  unfold tpeColumnInput
  simp only [map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [born_monomial_expansion]
  have hcolumn :
      ((Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
        (tpeMomentMatrix (k := k) V)
        (EuclideanSpace.single ((j,j),((fun _ => j),(fun _ => j))) 1)).ofLp =
      fun z => tpeMomentMatrix (k := k) V z ((j,j),((fun _ => j),(fun _ => j))) := by
    funext z
    simp [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,PiLp.single_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,hcolumn,tpeBornTest,WithLp.ofLp_toLp,Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp only [apply_ite star,star_zero,mul_ite,mul_zero,tpeMomentMatrix,Matrix.of_apply]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [tpeMomentMatrix,columnMonomial,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,star_mul,star_star,columnProjector,Matrix.vecMulVec,Matrix.of_apply]
  ring

theorem averagedBornMoment_eq_contraction {d k : ℕ}
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (hμ : MeasureTheory.Integrable (unitaryMomentMap d k) μ)
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) :
    averagedBornMoment μ u rows cols =
      inner ℂ (tpeBornTest u rows cols) (averagedMoment d k μ (tpeColumnInput d k)) := by
  let X := tpeColumnInput d k
  let Y := tpeBornTest u rows cols
  have heval := (ContinuousLinearMap.apply ℂ
    (EuclideanSpace ℂ (MomentIndex d k)) X).integrable_comp hμ
  calc
    _ = ∫ U, inner ℂ Y (unitaryMomentMap d k U X) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun U => (tpe_born_integrand
        (U : Matrix (Fin d) (Fin d) ℂ) u rows cols).symm)
    _ = inner ℂ Y (∫ U, unitaryMomentMap d k U X ∂μ) :=
      (innerSL ℂ Y).integral_comp_comm heval
    _ = _ := by rw [averagedMoment,ContinuousLinearMap.integral_apply hμ X]

/-- Exactly the sqrt(d)*lambda replacement estimate after HKOT23 Eq. (111),
for arbitrary integrable ensembles, including a Haar reference ensemble. -/
theorem averagedBornMoment_tpe_bound {d k : ℕ}
    (μ ν : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (hμ : MeasureTheory.Integrable (unitaryMomentMap d k) μ)
    (hν : MeasureTheory.Integrable (unitaryMomentMap d k) ν)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (lam : ℝ) (hlam : ‖averagedMoment d k μ-averagedMoment d k ν‖ ≤ lam) :
    ‖averagedBornMoment μ u rows cols-averagedBornMoment ν u rows cols‖ ≤
      Real.sqrt d*lam := by
  rw [averagedBornMoment_eq_contraction μ hμ,averagedBornMoment_eq_contraction ν hν,
    ← inner_sub_right,← ContinuousLinearMap.sub_apply]
  exact tpe_born_contraction u hu rows cols _ _ lam hlam

theorem unitaryMomentMap_continuous (d k : ℕ) : Continuous (unitaryMomentMap d k) := by
  have he (i j : Fin d) : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hmatrix : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      tpeMomentMatrix (k := k) (U : Matrix (Fin d) (Fin d) ℂ)) := by
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    simp only [tpeMomentMatrix,Matrix.of_apply]
    exact ((he _ _).mul (he _ _).star).mul
      (continuous_finsetProd _ (fun q _ => (he _ _).mul (he _ _).star))
  have hc := (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact hc.comp hmatrix

theorem unitaryMomentMap_integrable (d k : ℕ)
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (unitaryMomentMap d k) μ :=
  (unitaryMomentMap_continuous d k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)


end HKOT23
open HKOT23
theorem solution {d k : ℕ}
    (μ ν : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (rows cols : Fin k → Fin d)
    (lam : ℝ) (hlam : ‖averagedMoment d k μ-averagedMoment d k ν‖ ≤ lam) :
    ‖averagedBornMoment μ u rows cols-averagedBornMoment ν u rows cols‖ ≤
      Real.sqrt d*lam :=
  averagedBornMoment_tpe_bound μ ν (unitaryMomentMap_integrable d k μ)
    (unitaryMomentMap_integrable d k ν) u hu rows cols lam hlam

