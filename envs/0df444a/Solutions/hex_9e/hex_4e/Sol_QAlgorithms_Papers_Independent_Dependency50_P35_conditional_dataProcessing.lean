-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P35.conditional_dataProcessing
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:10:55.76837+00:00
-- url     : https://prove2.me/submissions/32c7cef4-6f54-4c74-9a7d-61d921f2376a

import Definitions.hex_84.hex_fd.Def_QAlgorithms_Papers_Independent_Dependency50_P35
import Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
import Theorems.hex_fc.hex_dc.Thm_QuantumChannel_isCompletelyPositive_sum_krausTerm
import Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone

noncomputable section

open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P35
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)

private theorem channel_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {E : Superop I J} (hE : IsChannel E) (X : Mat I) : (E X).trace = X.trace := by
  obtain ⟨m, K, hK, happly⟩ := hE
  change ∑ j, (K j)ᴴ * K j = 1 at hK
  rw [happly, krausApply]
  simp only [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_comm (K _ * X), ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul]

private theorem channel_psd {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {E : Superop I J} (hE : IsChannel E) {X : Mat I} (hX : X.PosSemidef) :
    (E X).PosSemidef := by
  obtain ⟨m, K, _, happly⟩ := hE
  rw [happly, krausApply]
  exact Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same (K k)

private theorem channel_substate {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {E : Superop I J} (hE : IsChannel E) {X : Mat I} (hX : Substate X) :
    Substate (E X) := by
  have htr : tr (E X) = tr X := congrArg Complex.re (channel_trace hE X)
  exact ⟨channel_psd hE hX.1, htr.symm ▸ hX.2.1, htr.symm ▸ hX.2.2⟩

private theorem id_tensor_channel {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] {E : Superop B C} (hE : IsChannel E) :
    IsChannel (idTensorSuperop (R := A) E) := by
  obtain ⟨m, K, hK, happly⟩ := hE
  let L (k : Fin m) := (1 : Mat A) ⊗ₖ K k
  refine ⟨m, L, ?_, ?_⟩
  · change ∑ k, (L k)ᴴ * L k = 1
    change ∑ k, (K k)ᴴ * K k = 1 at hK
    simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [← Matrix.one_kronecker_one (m := A) (n := B) (α := ℂ), ← hK]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  · intro X
    ext ⟨a, c⟩ ⟨a', c'⟩
    have left (k : Fin m) (d : A) (j : B) :
        (L k * X) (a, c) (d, j) = ∑ i, K k c i * X (a, i) (d, j) := by
      simp [L, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.one_apply, ite_mul]
    change E (Matrix.of fun i j => X (a, i) (a', j)) c c' =
      krausApply L X (a, c) (a', c')
    rw [happly]
    simp only [krausApply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp [Matrix.mul_apply (M := K _), Fintype.sum_prod_type, left, L,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      apply_ite (starRingEnd ℂ), mul_ite]

private theorem id_tensor_one {A B C : Type} [DecidableEq A] [Fintype B] [Fintype C]
    [DecidableEq B] {E : Superop B C} (hE : IsChannel E) (X : Mat B) :
    idTensorSuperop (R := A) E ((1 : Mat A) ⊗ₖ X) = (1 : Mat A) ⊗ₖ E X := by
  have hzero : E 0 = 0 := by
    obtain ⟨m, K, _, happly⟩ := hE
    simp [happly, krausApply]
  ext ⟨a, c⟩ ⟨a', c'⟩
  change E (Matrix.of fun i j => (1 : Mat A) a a' * X i j) c c' =
    (1 : Mat A) a a' * E X c c'
  by_cases h : a = a'
  · subst a'
    simp
    rfl
  · simp [h]
    exact congrFun (congrFun hzero c) c'

private theorem spectralPower_eq_rpow {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) (t : ℝ) : spectralPower X t = CFC.rpow X t := by
  by_cases ht : t = 0
  · subst t
    simp [spectralPower, CFC.rpow_zero X hX.nonneg]
  · rw [spectralPower, if_neg ht, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hX.nonneg]
    apply cfc_congr
    intro x _
    by_cases hx : x = 0
    · simp [hx, Real.zero_rpow ht]
    · simp [hx]

private theorem spectralPower_psd {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) (t : ℝ) : (spectralPower X t).PosSemidef := by
  rw [spectralPower_eq_rpow hX]
  exact Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg

-- A nonzero spectral power vanishes on exactly the same eigenspaces as the input.
private theorem spectralPower_mulVec_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) {t : ℝ} (ht : t ≠ 0) (v : I → ℂ) :
    spectralPower X t *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  let U := hX.1.eigenvectorUnitary
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else x ^ t
  have hspec : X = (U : Mat I) * diagonal (Complex.ofReal ∘ hX.1.eigenvalues) * (U : Mat I)ᴴ :=
    hX.1.spectral_theorem
  have hp : spectralPower X t =
      (U : Mat I) * diagonal (Complex.ofReal ∘ f ∘ hX.1.eigenvalues) * (U : Mat I)ᴴ := by
    rw [spectralPower, if_neg ht, hX.1.cfc_eq]
    rfl
  have hU := Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := U))
  rw [hp, congrArg (fun M : Mat I => M *ᵥ v) hspec]
  simp only [← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_zero (U : Mat I)]
  simp only [hU.eq_iff, Matrix.mulVec_diagonal,
    funext_iff, Pi.zero_apply, mul_eq_zero, Function.comp_apply, Complex.ofReal_eq_zero]
  apply forall_congr'
  intro i
  by_cases he : hX.1.eigenvalues i = 0
  · simp [f, he]
  · simp [f, he, Real.rpow_eq_zero (hX.eigenvalues_nonneg i) ht]

private theorem mul_eq_zero_iff_mulVec {I : Type} [Fintype I] (X Y : Mat I) :
    X * Y = 0 ↔ ∀ v : I → ℂ, X *ᵥ (Y *ᵥ v) = 0 := by
  simp only [Matrix.ext_iff_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec]

private theorem hermitian_mul_eq_zero_comm {I : Type} [Fintype I] {X Y : Mat I}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : X * Y = 0 ↔ Y * X = 0 := by
  constructor <;> intro h <;>
    simpa [Matrix.conjTranspose_mul, hX.eq, hY.eq] using congrArg Matrix.conjTranspose h

private theorem sandwich_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {X Y : Mat I}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : sandwich a X Y = 0 ↔ X * Y = 0 := by
  let t := (1 - a) / (2 * a)
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1.symm) (by positivity)
  let S := spectralPower Y t
  have hS : S.IsHermitian := (spectralPower_psd hY t).1
  change S * X * S = 0 ↔ X * Y = 0
  have hinner : S * X * S = 0 ↔ X * S = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩
    rw [mul_eq_zero_iff_mulVec]
    intro v
    apply (hX.dotProduct_mulVec_zero_iff (S *ᵥ v)).mp
    rw [Matrix.star_mulVec, hS.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec, dotProduct_zero]
  rw [hinner, hermitian_mul_eq_zero_comm hX.1 hS, hermitian_mul_eq_zero_comm hX.1 hY.1]
  simp only [mul_eq_zero_iff_mulVec, S, spectralPower_mulVec_eq_zero_iff hY ht]

private theorem sandwich_psd {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (sandwich a X Y).PosSemidef := by
  let S := spectralPower Y ((1 - a) / (2 * a))
  have hS : S.IsHermitian := (spectralPower_psd hY _).1
  simpa only [sandwich, S, hS.eq] using hX.mul_mul_conjTranspose_same S

private theorem tr_psd_nonneg {I : Type} [Fintype I] {X : Mat I}
    (hX : X.PosSemidef) : 0 ≤ tr X :=
  (Complex.nonneg_iff.mp hX.trace_nonneg).1

private theorem tr_psd_eq_zero_iff {I : Type} [Fintype I] {X : Mat I}
    (hX : X.PosSemidef) : tr X = 0 ↔ X = 0 := by
  rw [← hX.trace_eq_zero_iff]
  constructor
  · intro h
    apply Complex.ext h
    simpa using (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm
  · intro h
    simp [tr, h]

private theorem rawTrace_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ rawTrace a X Y :=
  tr_psd_nonneg (spectralPower_psd (sandwich_psd hX hY) _)

private theorem rawTrace_eq_zero_iff {I : Type} [Fintype I] [DecidableEq I]
    {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {X Y : Mat I}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : rawTrace a X Y = 0 ↔ X * Y = 0 := by
  have hS := sandwich_psd (a := a) hX hY
  rw [rawTrace, tr_psd_eq_zero_iff (spectralPower_psd hS a), ← sandwich_eq_zero_iff ha h1 hX hY]
  simp only [Matrix.ext_iff_mulVec (B := 0), Matrix.zero_mulVec,
    spectralPower_mulVec_eq_zero_iff hS ha.ne']

private theorem mul_ne_zero_of_dominates {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) (h0 : X ≠ 0)
    (hD : Dominates Y X) : X * Y ≠ 0 := by
  intro h
  have hYX := (hermitian_mul_eq_zero_comm hX.1 hY.1).mp h
  apply h0
  have hXX : X * X = 0 := by
    rw [mul_eq_zero_iff_mulVec]
    intro v
    exact hD ((mul_eq_zero_iff_mulVec Y X).mp hYX v)
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa only [hX.1.eq] using hXX)

private def asOperator (I : Type) [Fintype I] [DecidableEq I] :
    Mat I ≃⋆ₐ[ℂ] QuantumState.L (EuclideanSpace ℂ I) :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℂ)).symm

private theorem asOperator_eq {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    asOperator I X = Matrix.toLpLin 2 2 X := rfl

private theorem operator_trace {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    QuantumState.Tr (asOperator I X) = X.trace := by
  rw [asOperator_eq, Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]

private theorem operator_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {X : Mat I} (hX : X.PosSemidef) : 0 ≤ asOperator I X :=
  map_nonneg (asOperator I) hX.nonneg

private theorem operator_power {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {X : Mat I} (hX : X.PosSemidef) (t : ℝ) :
    asOperator I (spectralPower X t) = CFC.rpow (asOperator I X) t := by
  rw [spectralPower_eq_rpow hX, CFC.rpow_eq_pow, CFC.rpow_eq_pow,
    CFC.rpow_eq_cfc_real hX.nonneg, CFC.rpow_eq_cfc_real (operator_nonneg hX)]
  exact StarAlgHomClass.map_cfc (asOperator I) _ X (X.finite_real_spectrum.continuousOn _)
    (asOperator I).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    hX.1 (IsSelfAdjoint.map (show IsSelfAdjoint X from hX.1) (asOperator I))

private theorem operator_rawTrace {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℝ} {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (SandwichedRenyiRelativeEntropy.sandwichedQuasi a (asOperator I X) (asOperator I Y)).re =
      rawTrace a X Y := by
  have heq : asOperator I (sandwich a X Y) =
      CFC.rpow (asOperator I Y) ((1 - a) / (2 * a)) * asOperator I X *
        CFC.rpow (asOperator I Y) ((1 - a) / (2 * a)) := by
    simp only [sandwich, map_mul, operator_power hY]
  unfold SandwichedRenyiRelativeEntropy.sandwichedQuasi rawTrace tr
  rw [← heq, ← operator_power (sandwich_psd hX hY), operator_trace]

private theorem operator_support {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (X Y : Mat I) :
    SandwichedRenyiRelativeEntropy.SupportLE (asOperator I X) (asOperator I Y) ↔ Dominates Y X := by
  have hz (M : Mat I) (v : EuclideanSpace ℂ I) : asOperator I M v = 0 ↔
      M *ᵥ WithLp.ofLp v = 0 := by
    change WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) = WithLp.toLp 2 0 ↔ _
    exact (WithLp.equiv 2 (I → ℂ)).symm.injective.eq_iff
  change (∀ ⦃v⦄, v ∈ LinearMap.ker (asOperator I Y) → v ∈ LinearMap.ker (asOperator I X)) ↔
    (∀ ⦃w⦄, w ∈ LinearMap.ker Y.mulVecLin → w ∈ LinearMap.ker X.mulVecLin)
  simp only [LinearMap.mem_ker, hz, Matrix.mulVecLin_apply]
  constructor
  · intro h w hw
    exact h (v := WithLp.toLp 2 w) hw
  · intro h v hv
    exact h hv

private theorem channel_as_operator {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {E : Superop I J} (hE : IsChannel E) :
    ∃ Φ : QuantumChannel.CPTP (EuclideanSpace ℂ I) (EuclideanSpace ℂ J),
      ∀ X, Φ.toFun (asOperator I X) = asOperator J (E X) := by
  obtain ⟨m, K, hK, happly⟩ := hE
  let V (k : Fin m) := Matrix.toLpLin 2 2 (K k)
  let F : QuantumChannel.T (EuclideanSpace ℂ I) (EuclideanSpace ℂ J) :=
    ∑ k, QuantumChannel.krausTerm (V k)
  have hF (X : Mat I) : F (asOperator I X) = asOperator J (E X) := by
    simp only [F, happly, krausApply, map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    let bI := EuclideanSpace.basisFun I ℂ
    let bJ := EuclideanSpace.basisFun J ℂ
    change (K k).toLin bI.toBasis bJ.toBasis ∘ₗ X.toLin bI.toBasis bI.toBasis ∘ₗ
        ((K k).toLin bI.toBasis bJ.toBasis).adjoint =
      (K k * X * (K k)ᴴ).toLin bJ.toBasis bJ.toBasis
    rw [← Matrix.toLin_conjTranspose bI bJ, Matrix.toLin_mul bJ.toBasis bI.toBasis bJ.toBasis,
      Matrix.toLin_mul bI.toBasis bI.toBasis bJ.toBasis, LinearMap.comp_assoc]
  have hCP : QuantumChannel.IsCompletelyPositive F :=
    QuantumChannel.isCompletelyPositive_sum_krausTerm V
  let Φ : QuantumChannel.CPTP (EuclideanSpace ℂ I) (EuclideanSpace ℂ J) :=
    { toLinearMap := F
      map_cstarMatrix_nonneg' := (QuantumChannel.isCompletelyPositive_iff_cstarMatrix_nonneg F).mp hCP
      trace_map := by
        intro X
        obtain ⟨M, rfl⟩ := (asOperator I).surjective X
        change QuantumState.Tr (asOperator I M) = QuantumState.Tr (F (asOperator I M))
        rw [hF, operator_trace, operator_trace, channel_trace ⟨m, K, hK, happly⟩] }
  exact ⟨Φ, hF⟩

-- The finite values differ by a change of logarithm base. The infinite values agree
-- by the kernel criterion for either branch of the divergence.
private theorem divergence_operator_eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) {X Y : Mat I} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htr : 0 < tr X) : divergence a X Y = ((1 / Real.log 2 : ℝ) : EReal) *
      SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN a (asOperator I X) (asOperator I Y) := by
  have hraw := rawTrace_eq_zero_iff ha h1 hX hY
  have hlog : 0 < 1 / Real.log 2 := by positivity
  have hn : X ≠ 0 := by
    intro h
    simp [h, tr] at htr
  have hop : asOperator I X ≠ 0 := by simpa [map_eq_zero_iff] using hn
  have hfin (hM : X * Y ≠ 0) (hD : Dominates Y X ∨ a < 1)
      (hguard : ¬ ((1 < a ∧ ¬ Dominates Y X) ∨ (a < 1 ∧ rawTrace a X Y = 0))) :
      divergence a X Y = ((1 / Real.log 2 : ℝ) : EReal) *
        SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN a (asOperator I X) (asOperator I Y) := by
    have hpos : 0 < rawTrace a X Y / tr X :=
      div_pos (lt_of_le_of_ne (rawTrace_nonneg hX hY) (Ne.symm (hraw.not.mpr hM))) htr
    have hbranch : X * Y ≠ 0 ∧ (Dominates Y X ∨ a < 1) := ⟨hM, hD⟩
    have hguard' : ¬ ((1 < a ∧
        ¬ SandwichedRenyiRelativeEntropy.SupportLE (asOperator I X) (asOperator I Y)) ∨
        (a < 1 ∧ asOperator I X ≠ 0 ∧
          (SandwichedRenyiRelativeEntropy.sandwichedQuasi a (asOperator I X) (asOperator I Y)).re = 0)) := by
      simpa [operator_support, operator_rawTrace hX hY, hop] using hguard
    rw [divergence, if_pos hbranch, elog, if_pos hpos,
      SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN, if_neg hguard',
      SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv, operator_rawTrace hX hY, operator_trace,
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    simp only [tr, Real.logb]
    ring
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · by_cases hM : X * Y = 0
    · simp [divergence, hM, SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN,
        hlt, hop, operator_rawTrace hX hY, hraw.mpr hM]
      simpa only [one_div] using (EReal.coe_mul_top_of_pos hlog).symm
    · exact hfin hM (Or.inr hlt) (by simp [hlt, hlt.not_gt, hraw.not.mpr hM])
  · by_cases hD : Dominates Y X
    · exact hfin (mul_ne_zero_of_dominates hX hY hn hD) (Or.inl hD) (by simp [hD, hgt.not_gt])
    · simp [divergence, hD, hgt.not_gt, hgt,
        SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN, operator_support]
      simpa only [one_div] using (EReal.coe_mul_top_of_pos hlog).symm

private theorem divergence_channel_mono {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {E : Superop I J} (hE : IsChannel E)
    {a : ℝ} (ha : (1/2 : ℝ) ≤ a ∧ a ≠ 1) {X Y : Mat I}
    (hX : Substate X) (hY : Y.PosSemidef) : divergence a (E X) (E Y) ≤ divergence a X Y := by
  have hEX := channel_substate hE hX
  have hEY := channel_psd hE hY
  have hn {K : Type} [Fintype K] {M : Mat K} (hM : 0 < tr M) : Nonempty K := by
    by_contra h
    let : IsEmpty K := not_nonempty_iff.mp h
    simp [tr, Matrix.trace_eq_zero_of_isEmpty] at hM
  let : Nonempty I := hn hX.2.1
  let : Nonempty J := hn hEX.2.1
  obtain ⟨Φ, hΦ⟩ := channel_as_operator hE
  have h := SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone Φ ha.1 ha.2
    (operator_nonneg hX.1) (operator_nonneg hY)
  rw [hΦ, hΦ] at h
  rw [divergence_operator_eq (by linarith [ha.1]) ha.2 hEX.1 hEY hEX.2.1,
    divergence_operator_eq (by linarith [ha.1]) ha.2 hX.1 hY hX.2.1]
  exact mul_le_mul_of_nonneg_left h (by norm_cast; positivity)

/-- Processing the conditioning register by a quantum channel increases conditional Rényi entropy. -/
theorem solution {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a : ℝ) (ha : (1/2 : ℝ) ≤ a ∧ a ≠ 1) (rho : Mat (A × B)) (hr : Substate rho)
    (E : Superop B C) (hE : IsChannel E) :
    conditionalRenyi a rho ≤ conditionalRenyi a (idTensorSuperop E rho) := by
  apply sSup_le
  rintro _ ⟨sigma, hσ, rfl⟩
  have h := divergence_channel_mono (id_tensor_channel (A := A) hE) ha hr
    (Matrix.PosSemidef.one.kronecker hσ.1)
  rw [id_tensor_one hE] at h
  exact (EReal.neg_le_neg_iff.mpr h).trans (le_sSup ⟨E sigma, channel_substate hE hσ, rfl⟩)
