-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.partialTraceMonotonicity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T20:42:13.542185+00:00
-- url     : https://prove2.me/submissions/d435534c-8cde-4ced-b211-562322cc26c0

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_7a.hex_de.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_klein
import Theorems.hex_d5.hex_ce.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_liebThreeMatrix
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (logMatrix)
set_option maxHeartbeats 800000

open MeasureTheory QAlgorithms Filter Topology
open scoped MatrixOrder Kronecker
open NormedSpace (exp)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (klein liebThreeMatrix)

namespace PartialTraceProof
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

set_option linter.unusedSectionVars false
private def K (S D : Mat A) (x : ℝ) :=
  (S + (x : ℂ) • (1 : Mat A))⁻¹ * D * (S + (x : ℂ) • (1 : Mat A))⁻¹

private def L (S D : Mat A) := ∫ u : ℝ in Set.Ioi 0, K S D u

private lemma exp_pd {H : Mat A} (h : IsSelfAdjoint H) : (exp H).PosDef :=
  (nonneg_iff_posSemidef.mp h.exp_nonneg).posDef_iff_isUnit.mpr (Matrix.isUnit_exp H)

private lemma logHerm (Z : Mat A) : IsSelfAdjoint (CFC.log Z) := by
  unfold CFC.log
  exact cfc_predicate _ _

private lemma xlog {X : Mat A} (h : X.PosDef) :
    cfc (fun x : ℝ => x * Real.log x) X = X * CFC.log X := by
  unfold CFC.log
  rw [h.1.cfc_eq, h.1.cfc_eq]
  conv => rhs; lhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp

private lemma resolv (S : Mat A) (x : ℝ) :
    resolvent (-S) x = (S + (x : ℂ) • (1 : Mat A))⁻¹ := by
  have h : (x : ℂ) • (1 : Mat A) = x • (1 : Mat A) := by
    ext i j; simp [Complex.real_smul]
  rw [resolvent, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one, add_comm, h,
    Matrix.nonsing_inv_eq_ringInverse]

private lemma inv_comm {X Y : Mat A} (h : Commute X Y) : Commute X⁻¹ Y := by
  by_cases hi : IsUnit X
  · obtain ⟨i⟩ := hi.nonempty_invertible
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact h.invOf_left
  rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ hi]
  exact Commute.zero_left _

private lemma commute_integral {S T : Mat A} (hs : S.PosDef) (hst : Commute S T)
    (hi : IntegrableOn (K S T) (Set.Ioi 0)) : L S T = S⁻¹ * T := by
  let P : ℝ → Mat A := fun u => -resolvent (-S) u * T
  have hd (u : ℝ) (hu : u ∈ Set.Ici 0) : HasDerivAt P (K S T u) u := by
    have hmem : u ∈ resolventSet ℝ (-S) := by
      change IsUnit (algebraMap ℝ (Mat A) u - -S)
      rw [sub_neg_eq_add, add_comm, Algebra.algebraMap_eq_smul_one]
      exact (hs.add_posSemidef (PosSemidef.one.smul (show 0 ≤ u from hu))).isUnit
    have h := ((spectrum.hasDerivAt_resolvent_const_left hmem).neg).mul_const T
    have hc : Commute (S + (u : ℂ) • (1 : Mat A))⁻¹ T :=
      inv_comm (hst.add_left ((Commute.one_left T).smul_left _))
    rw [neg_neg, sq, resolv, Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc] at h
    exact h
  have hz : Tendsto P atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x) atTop (Bornology.cobounded ℝ) :=
      tendsto_norm_atTop_iff_cobounded.mp tendsto_norm_atTop_atTop
    have hv := (spectrum.resolvent_tendsto_cobounded (-S)).comp ht
    simpa [P, Function.comp_def] using (hv.neg.mul_const T)
  unfold L
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hz]
  simp [P, resolv]

private def liftB (A : Type) [Fintype A] [DecidableEq A] :
    Mat B →⋆ₐ[ℂ] Mat (A × B) where
  toFun X := (1 : Mat A) ⊗ₖ X
  map_zero' := by simp
  map_add' X Y := by rw [kronecker_add]
  map_one' := by simp
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul]
    simp
  map_star' X := by simp [Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

private lemma lift_pos {X : Mat B} (hx : X.PosDef) : (liftB A X).PosDef :=
  PosDef.one.kronecker hx

private lemma log_lift {X : Mat B} (hx : X.PosDef) :
    CFC.log (liftB A X) = liftB A (CFC.log X) := by
  have hc : Continuous (liftB A (B := B)) :=
    (liftB A).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  exact (StarAlgHomClass.map_cfc (liftB A) Real.log X (X.finite_real_spectrum.continuousOn _)
    hc hx.1 (lift_pos hx).1).symm

private lemma lift_inv (X : Mat B) (hx : X.PosDef) :
    (liftB A X)⁻¹ = liftB A X⁻¹ := by
  have h := Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit)
  have h' := Matrix.nonsing_inv_mul (liftB A X)
    ((Matrix.isUnit_iff_isUnit_det _).mp (lift_pos hx).isUnit)
  apply left_inv_eq_right_inv h'
  rw [← map_mul, h, map_one]

private lemma marginal_pd [Nonempty A] {X : Mat (A × B)} (hx : X.PosDef) :
    (traceLeft X).PosDef := by
  have e : traceLeft X = ∑ a : A, X.submatrix (Prod.mk a) (Prod.mk a) := by
    ext i j; simp [traceLeft, Matrix.sum_apply]
  rw [e]
  exact posDef_sum Finset.univ_nonempty fun a _ =>
    hx.submatrix fun i j hij => congrArg Prod.snd hij

private lemma pairing (X : Mat (A × B)) (Y : Mat B) :
    (X * liftB A Y).trace = (traceLeft X * Y).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, traceLeft,
    of_apply, Finset.sum_mul, liftB]
  simp [one_apply, mul_ite]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma marginal_trace (X : Mat (A × B)) : (traceLeft X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, traceLeft, of_apply]
  exact Finset.sum_comm


private lemma trace_int {f : ℝ → Mat A} (hi : IntegrableOn f (Set.Ioi 0)) :
    (∫ u : ℝ in Set.Ioi 0, f u).trace = ∫ u : ℝ in Set.Ioi 0, (f u).trace :=
  ((Matrix.traceLinearMap A ℂ ℂ).toContinuousLinearMap.integral_comp_comm hi).symm

private lemma kernel_int [Nonempty A] {S T : Mat A} (hs : S.PosDef) (ht : T.PosDef) :
    IntegrableOn (K S T) (Set.Ioi 0) := by
  have h := (liebThreeMatrix 1 S T PosDef.one hs ht).1
  simp only [Matrix.one_mul, IntegrableOn, Measure.restrict_congr_set
    (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ))).symm] at h
  exact h

private lemma pointwise {G : Mat (A × B)} {T : Mat B} (hg : (traceLeft G).PosDef)
    {u : ℝ} (hu : 0 ≤ u) :
    (G * K (liftB A (traceLeft G)) (liftB A T) u).trace =
      (T * K (traceLeft G) (traceLeft G) u).trace := by
  let S := traceLeft G
  have h : (S + (u : ℂ) • 1).PosDef :=
    hg.add_posSemidef (PosSemidef.one.smul (Complex.zero_le_real.mpr hu))
  have eq : K (liftB A S) (liftB A T) u = liftB A (K S T u) := by
    unfold K
    rw [map_mul, map_mul, ← lift_inv _ h, map_add, map_smul, map_one]
  rw [eq, pairing]
  let V := (S + (u : ℂ) • 1)⁻¹
  change (S * (V * T * V)).trace = (T * (V * S * V)).trace
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle _ T V,
    trace_mul_comm _ T]
  simp only [Matrix.mul_assoc]

private lemma majorant [Nonempty A] [Nonempty B] {G : Mat (A × B)} {T : Mat B}
    (hg : G.PosDef) (ht : T.PosDef) :
    (exp (CFC.log G - CFC.log (liftB A (traceLeft G)) + CFC.log (liftB A T))).trace.re
      ≤ T.trace.re := by
  let S := traceLeft G
  have hs : S.PosDef := marginal_pd hg
  have m := (liebThreeMatrix G (liftB A S) (liftB A T) hg (lift_pos hs) (lift_pos ht)).2.1
  have hi := kernel_int (lift_pos (A := A) hs) (lift_pos ht)
  have hj := kernel_int hs hs
  have h1 : L S S = 1 := by
    rw [commute_integral hs (Commute.refl _) hj, Matrix.nonsing_inv_mul S
      ((Matrix.isUnit_iff_isUnit_det _).mp hs.isUnit)]
  have ht' : (∫ u : ℝ in Set.Ioi 0, G * K (liftB A S) (liftB A T) u).trace = T.trace := by
    rw [trace_int (Integrable.const_mul hi G)]
    calc
      _ = ∫ u : ℝ in Set.Ioi 0, (T * K S S u).trace := by
        apply setIntegral_congr_fun measurableSet_Ioi
        exact fun u hu => pointwise (marginal_pd hg) (le_of_lt hu)
      _ = T.trace := by
        rw [← trace_int (Integrable.const_mul hj T), integral_const_mul_of_integrable hj]
        change (T * L S S).trace = _
        rw [h1, Matrix.mul_one]
  rw [integral_Ici_eq_integral_Ioi] at m
  have he : (fun u : ℝ => G * (liftB A S + (u : ℂ) • 1)⁻¹ * liftB A T *
      (liftB A S + (u : ℂ) • 1)⁻¹) = (fun u => G * K (liftB A S) (liftB A T) u) := by
    funext u; simp only [K, Matrix.mul_assoc]
  rw [he, ht'] at m
  exact m

private lemma finiteD {X Y : Mat A} (hx : X.PosDef) (hy : Y.PosDef) :
    (relativeEntropy X Y).toReal = (X * (CFC.log X - CFC.log Y)).trace.re := by
  have hi : Function.Injective Y.mulVecLin := mulVec_injective_iff_isUnit.mpr hy.isUnit
  have hs : IsSupported X Y := by
    unfold IsSupported; rw [LinearMap.ker_eq_bot.mpr hi]; exact bot_le
  rw [relativeEntropy, if_pos hs, EReal.toReal_coe, xlog hx, Matrix.mul_sub]
  rfl

end PartialTraceProof

open PartialTraceProof
theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (rho gamma : Mat (A × B))
    (hr : rho.PosDef) (hg : gamma.PosDef) (_ht : rho.trace = gamma.trace) :
    (relativeEntropy (traceLeft rho) (traceLeft gamma)).toReal ≤ (relativeEntropy rho gamma).toReal ∧
      ((relativeEntropy (traceLeft rho) (traceLeft gamma)).toReal = (relativeEntropy rho gamma).toReal ↔
        logMatrix rho - logMatrix gamma =
          Matrix.kronecker (1 : Mat A) (logMatrix (traceLeft rho) - logMatrix (traceLeft gamma))) := by
  let r := traceLeft rho
  let g := traceLeft gamma
  have pr : r.PosDef := marginal_pd hr
  have pg : g.PosDef := marginal_pd hg
  let H := CFC.log gamma - CFC.log (liftB A g) + CFC.log (liftB A r)
  have hh : IsSelfAdjoint H := ((logHerm gamma).sub (logHerm _)).add (logHerm _)
  let Z := exp H
  have pz : Z.PosDef := exp_pd hh
  have lz : CFC.log Z = H := CFC.log_exp H hh
  have tz : Z.trace.re ≤ rho.trace.re :=
    (majorant hg pr).trans_eq (congrArg Complex.re (marginal_trace rho))
  have gap : (relativeEntropy rho gamma).toReal - (relativeEntropy r g).toReal =
      (relativeEntropy rho Z).toReal := by
    rw [finiteD hr hg, finiteD pr pg, finiteD hr pz, lz]
    have hd : CFC.log rho - H = CFC.log rho - CFC.log gamma - liftB A (CFC.log r - CFC.log g) := by
      unfold H
      rw [log_lift pg, log_lift pr, map_sub]
      abel
    rw [hd, Matrix.mul_sub rho _ (liftB A _), trace_sub, Complex.sub_re, pairing]
  have hk := klein rho Z hr pz
  rw [trace_sub, Complex.sub_re] at hk
  have nn := sub_nonneg.mpr tz
  refine ⟨sub_nonneg.mp (gap.symm ▸ nn.trans hk.1), ?_⟩
  change (relativeEntropy r g).toReal = (relativeEntropy rho gamma).toReal ↔
    CFC.log rho - CFC.log gamma = liftB A (CFC.log r - CFC.log g)
  have link : CFC.log rho - CFC.log gamma = liftB A (CFC.log r - CFC.log g) ↔
      CFC.log rho = H := by
    unfold H
    rw [log_lift pg, log_lift pr, map_sub, sub_eq_iff_eq_add]
    abel
  rw [link]
  constructor
  · intro he
    have hz : (relativeEntropy rho Z).toReal = 0 := gap.symm.trans (sub_eq_zero.mpr he.symm)
    have eq := hk.2.mp (le_antisymm (hz.le.trans nn) hk.1)
    exact (congrArg CFC.log eq).trans lz
  · intro he
    have eq : rho = Z := (CFC.exp_log rho hr.isStrictlyPositive).symm.trans (congrArg exp he)
    have z := hk.2.mpr eq
    have zz := congrArg (fun X : Mat (A × B) => X.trace.re) eq
    rw [zz, sub_self] at z
    exact (sub_eq_zero.mp (gap.trans z)).symm

end
