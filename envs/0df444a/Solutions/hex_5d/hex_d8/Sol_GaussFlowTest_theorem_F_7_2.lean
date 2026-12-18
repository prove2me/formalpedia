-- Prove2me | solution 2 for GaussFlowTest.theorem_F_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:35:26.731392+00:00
-- url     : https://prove2.me/submissions/7ee78d67-e5b3-4e51-9b54-a31bcba71427
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Theorems.hex_5c.hex_81.Thm_GaussFlowTest_theorem_D_5
import Theorems.hex_ec.hex_07.Thm_GaussFlowTest_lemma_D_1
import Theorems.hex_90.hex_cd.Thm_GaussFlowTest_theorem_D_6
import Theorems.hex_7a.hex_52.Thm_GaussFlowTest_lemma_F_4
import Theorems.hex_2e.hex_ef.Thm_GaussFlowTest_lemma_F_5
import Theorems.hex_44.hex_7a.Thm_GaussFlowTest_lemma_F_6
import Theorems.hex_64.hex_1e.Thm_GaussFlowTest_eq_D_101
import Theorems.hex_28.hex_88.Thm_GaussFlowTest_lemma_F_14


namespace W3F7

open GaussFlowTest GaussTesting

theorem spec_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hAsa : IsSelfAdjoint A) (β : ℝ) (hA0 : 0 ≤ A)
    (hAle : A ≤ algebraMap ℝ (E →L[ℂ] E) β) :
    ∀ z ∈ spectrum ℂ A, z ∈ Complex.ofReal '' Set.Icc 0 β := by
  intro z hz
  have hzr := hAsa.mem_spectrum_eq_re hz
  have hre : z.re ∈ spectrum ℝ A := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    have : algebraMap ℝ ℂ z.re = z := hzr.symm
    rw [this]; exact hz
  refine ⟨z.re, ⟨spectrum_nonneg_of_nonneg hA0 hre, ?_⟩, hzr.symm⟩
  exact (le_algebraMap_iff_spectrum_le (ha := hAsa)).1 hAle _ hre

section SG
variable {α : Type*}

theorem proj_fix_of_le (K L : ClosedSubmodule ℂ (Ell2 α)) (h : K ≤ L) :
    proj L * proj K = proj K := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.mul_apply]
  unfold proj
  exact Submodule.starProjection_eq_self_iff.2 (h (Submodule.starProjection_apply_mem _ x))

theorem proj_sa (K : ClosedSubmodule ℂ (Ell2 α)) : IsSelfAdjoint (proj K) :=
  isSelfAdjoint_starProjection _

theorem proj_idem (K : ClosedSubmodule ℂ (Ell2 α)) : proj K * proj K = proj K :=
  proj_fix_of_le K K le_rfl

theorem proj_pos (K : ClosedSubmodule ℂ (Ell2 α)) : (proj K).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  exact ⟨proj_sa K, fun x => Submodule.re_inner_starProjection_nonneg _ x⟩

theorem fix_right_of_left {A P : Ell2 α →L[ℂ] Ell2 α} (hA : IsSelfAdjoint A)
    (hP : IsSelfAdjoint P) (h : A * P = P) : P * A = P := by
  have := congrArg star h
  rwa [star_mul, hA.star_eq, hP.star_eq] at this

set_option maxHeartbeats 1000000 in
/-- spectral gap from the operator inequality of Lemma F.6 -/
theorem specgap_of_ineq (K1 K2 K3 : ClosedSubmodule ℂ (Ell2 α)) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (h : ((proj (K1 ⊓ K2 ⊓ K3) + (β : ℂ) • (1 - proj (K1 ⊓ K2 ⊓ K3))) -
      (1 / 3 : ℂ) • (proj K1 + proj K2 + proj K3)).IsPositive) :
    SpecGap ((1 / 3 : ℂ) • (proj K1 + proj K2 + proj K3)) β := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = proj (K1 ⊓ K2 ⊓ K3) := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = (1 / 3 : ℂ) • (proj K1 + proj K2 + proj K3) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Ell2 α →L[ℂ] Ell2 α, Q = 1 - P := ⟨_, rfl⟩
  rw [← hPdef, ← hTdef] at h
  rw [← hTdef]
  have hPsa : IsSelfAdjoint P := hPdef ▸ proj_sa _
  have hQsa : IsSelfAdjoint Q := hQdef ▸ (IsSelfAdjoint.one _).sub hPsa
  have hPP : P * P = P := hPdef ▸ proj_idem _
  have h1 : proj K1 * P = P := hPdef ▸ proj_fix_of_le _ _ (inf_le_left.trans inf_le_left)
  have h2 : proj K2 * P = P := hPdef ▸ proj_fix_of_le _ _ (inf_le_left.trans inf_le_right)
  have h3 : proj K3 * P = P := hPdef ▸ proj_fix_of_le _ _ inf_le_right
  have hc : IsSelfAdjoint (1 / 3 : ℂ) := by
    rw [IsSelfAdjoint, star_div₀, star_one]; norm_num
  have hTsa : IsSelfAdjoint T :=
    hTdef ▸ hc.smul (((proj_sa K1).add (proj_sa K2)).add (proj_sa K3))
  have hTP : T * P = P := by
    rw [hTdef, smul_mul_assoc, add_mul, add_mul, h1, h2, h3]
    rw [show P + P + P = (3 : ℂ) • P by
      rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
    rw [smul_smul]; norm_num
  have hPT : P * T = P := fix_right_of_left hTsa hPsa hTP
  have hPQ : P * Q = 0 := by rw [hQdef, mul_sub, mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by rw [hQdef, sub_mul, one_mul, hPP, sub_self]
  have hQQ : Q * Q = Q := by
    rw [hQdef, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPP]; abel
  obtain ⟨A, hAdef⟩ : ∃ A, A = Q * T * Q := ⟨_, rfl⟩
  have hPQ1 : P + Q = 1 := by rw [hQdef]; abel
  have hTA : T = P + A := by
    have e : T = (P + Q) * T * (P + Q) := by rw [hPQ1, one_mul, mul_one]
    rw [e, add_mul, add_mul, mul_add, mul_add, hPT, hPP, hAdef]
    have e1 : Q * T * P = 0 := by rw [mul_assoc, hTP, hQP]
    rw [e1, hPQ]; abel
  have hAP : A * P = 0 := by rw [hAdef, mul_assoc, hQP, mul_zero]
  have hPA : P * A = 0 := by rw [hAdef, ← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul]
  have hAsa : IsSelfAdjoint A := by
    have := hTsa.conjugate' Q
    rwa [hQsa.star_eq, ← hAdef] at this
  have hQU : Q = ((K1 ⊓ K2 ⊓ K3 : ClosedSubmodule ℂ (Ell2 α)) : Submodule ℂ (Ell2 α))ᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', hQdef, hPdef]
    rfl
  have hTpos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨hTsa, fun x => ?_⟩
    have a1 := (proj_pos K1).re_inner_nonneg_left x
    have a2 := (proj_pos K2).re_inner_nonneg_left x
    have a3 := (proj_pos K3).re_inner_nonneg_left x
    rw [ContinuousLinearMap.reApplyInnerSelf, hTdef]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, inner_smul_left,
      inner_add_left, map_add]
    have hc3 : (starRingEnd ℂ) (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
      rw [map_div₀, map_one, map_ofNat]; push_cast; ring
    try simp only [hc3]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.add_re] at a1 a2 a3 ⊢
    have := add_nonneg (add_nonneg a1 a2) a3
    exact mul_nonneg (by norm_num) this
  have hApos : A.IsPositive := by
    have := hTpos.conj_starProjection
      ((K1 ⊓ K2 ⊓ K3 : ClosedSubmodule ℂ (Ell2 α)) : Submodule ℂ (Ell2 α))ᗮ
    rw [← hQU] at this
    rw [hAdef]
    exact this
  have hA0 : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).2 hApos
  have hXpos : (Q * ((P + (β : ℂ) • (1 - P)) - T) * Q).IsPositive := by
    have := h.conj_starProjection
      ((K1 ⊓ K2 ⊓ K3 : ClosedSubmodule ℂ (Ell2 α)) : Submodule ℂ (Ell2 α))ᗮ
    rw [← hQU] at this
    exact this
  have hX : Q * ((P + (β : ℂ) • (1 - P)) - T) * Q = (β : ℂ) • Q - A := by
    rw [← hQdef, mul_sub, mul_add, mul_smul_comm, sub_mul, add_mul, smul_mul_assoc, hQP,
      zero_mul, zero_add, hQQ, hQQ, hAdef]
  rw [hX] at hXpos
  have hPpos : P.IsPositive := hPdef ▸ proj_pos _
  have hAle : A ≤ algebraMap ℝ (Ell2 α →L[ℂ] Ell2 α) β := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
    have e : algebraMap ℝ (Ell2 α →L[ℂ] Ell2 α) β - A = (β : ℂ) • P + ((β : ℂ) • Q - A) := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (Ell2 α →L[ℂ] Ell2 α), Algebra.algebraMap_eq_smul_one,
        hQdef, smul_sub]
      have : (algebraMap ℝ ℂ β) = (β : ℂ) := rfl
      rw [this]
      abel
    rw [e]
    refine ContinuousLinearMap.IsPositive.add ?_ hXpos
    exact hPpos.smul_of_nonneg (by simpa using hβ0)
  have hspA := spec_sub A hAsa β hA0 hAle
  intro z hz
  by_contra hnot
  have hz1 : z ≠ 1 := fun h => hnot (Or.inl (Set.mem_singleton_iff.2 h))
  have hzA : z ∉ spectrum ℂ A := fun h => hnot (Or.inr (hspA z h))
  rw [spectrum.mem_iff] at hz
  rw [spectrum.mem_iff, not_not] at hzA
  apply hz
  obtain ⟨u, hu⟩ := hzA
  obtain ⟨X, hXdef⟩ : ∃ X, X = algebraMap ℂ (Ell2 α →L[ℂ] Ell2 α) z - A := ⟨_, rfl⟩
  rw [← hXdef] at hu
  have hXP : X * P = z • P := by
    rw [hXdef, sub_mul, hAP, sub_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hPX : P * X = z • P := by
    rw [hXdef, mul_sub, hPA, sub_zero, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hcomm : Commute (u : Ell2 α →L[ℂ] Ell2 α) P := by
    rw [hu]; exact hXP.trans hPX.symm
  have hcommi : Commute (↑u⁻¹ : Ell2 α →L[ℂ] Ell2 α) P := hcomm.units_inv_left
  have hsplit : algebraMap ℂ (Ell2 α →L[ℂ] Ell2 α) z - T = X - P := by
    rw [hTA, hXdef]; abel
  rw [hsplit]
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have hQX : Q * X = X * Q := by
    rw [hQdef, sub_mul, mul_sub, one_mul, mul_one, hXP, hPX]
  refine isUnit_iff_exists.2 ⟨(↑u⁻¹ : Ell2 α →L[ℂ] Ell2 α) * Q + (z - 1)⁻¹ • P, ?_, ?_⟩
  · have e1 : (X - P) * ((↑u⁻¹ : Ell2 α →L[ℂ] Ell2 α) * Q) = Q := by
      rw [sub_mul, ← mul_assoc, ← hu, Units.mul_inv, one_mul, ← mul_assoc, ← hcommi.eq,
        mul_assoc, hPQ, mul_zero, sub_zero]
    have e2 : (X - P) * ((z - 1)⁻¹ • P) = P := by
      rw [mul_smul_comm, sub_mul, hXP, hPP, show z • P - P = (z - 1) • P by rw [sub_smul, one_smul], smul_smul, inv_mul_cancel₀ hz1',
        one_smul]
    rw [mul_add, e1, e2, hQdef]; abel
  · have e1 : ((↑u⁻¹ : Ell2 α →L[ℂ] Ell2 α) * Q) * (X - P) = Q := by
      rw [mul_sub, mul_assoc, hQX, ← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_assoc, hQP,
        mul_zero, sub_zero]
    have e2 : ((z - 1)⁻¹ • P) * (X - P) = P := by
      rw [smul_mul_assoc, mul_sub, hPX, hPP, show z • P - P = (z - 1) • P by rw [sub_smul, one_smul], smul_smul, inv_mul_cancel₀ hz1',
        one_smul]
    rw [add_mul, e1, e2, hQdef]; abel
end SG

end W3F7


namespace W3F7

open GaussFlowTest GaussTesting

theorem reindexVec_apply' {α β : Type*} (e : α ≃ β) (f : Ell2 β) (a : α) :
    reindexVec e f a = f (e a) := rfl

theorem inner_reindexVec' {α β : Type*} (e : α ≃ β) (f g : Ell2 β) :
    inner ℂ (reindexVec e f) (reindexVec e g) = inner ℂ f g := by
  simp only [lp.inner_eq_tsum, reindexVec_apply']
  exact e.tsum_eq (fun b => inner ℂ (f b) (g b))

theorem permVec_add' {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) (f g : Ell2 (Fin k → ι)) :
    permVec σ (f + g) = permVec σ f + permVec σ g := by
  ext x; simp only [permVec_apply, lp.coeFn_add, Pi.add_apply]

theorem permVec_smul' {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) (c : ℂ) (f : Ell2 (Fin k → ι)) :
    permVec σ (c • f) = c • permVec σ f := by
  ext x; simp only [permVec_apply, lp.coeFn_smul, Pi.smul_apply]

theorem permVec_zero' {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permVec σ (0 : Ell2 (Fin k → ι)) = 0 := by
  ext x; simp only [permVec_apply, lp.coeFn_zero, Pi.zero_apply]

theorem norm_permVec {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) (f : Ell2 (Fin k → ι)) :
    ‖permVec σ f‖ = ‖f‖ := by
  have h : inner ℂ (permVec σ f) (permVec σ f) = inner ℂ f f := inner_reindexVec' _ f f
  have h2 : ‖permVec σ f‖ ^ 2 = ‖f‖ ^ 2 := by
    have a := @inner_self_eq_norm_sq ℂ _ _ _ _ (permVec σ f)
    have b := @inner_self_eq_norm_sq ℂ _ _ _ _ f
    rw [← a, ← b, h]
  have := norm_nonneg (permVec σ f)
  have := norm_nonneg f
  nlinarith [sq_nonneg (‖permVec σ f‖ - ‖f‖), sq_nonneg (‖permVec σ f‖ + ‖f‖)]

theorem permVec_continuous {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Continuous (permVec σ : Ell2 (Fin k → ι) → Ell2 (Fin k → ι)) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  have : permVec σ f - permVec σ g = permVec σ (f - g) := by
    ext x; simp only [permVec_apply, lp.coeFn_sub, Pi.sub_apply]
  rw [this, norm_permVec]

theorem permInv_closure {ι : Type*} {q : ℕ} (S : Set (Ell2 (Fin q → ι)))
    (hS : ∀ σ : Equiv.Perm (Fin q), ∀ f ∈ S, permVec σ f ∈ S) :
    PermInvariant ((Submodule.span ℂ S).closure) := by
  intro σ f hf
  have hf' : f ∈ (Submodule.span ℂ S).topologicalClosure := hf
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf'
  show permVec σ f ∈ (Submodule.span ℂ S).topologicalClosure
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  have hC : IsClosed {v : Ell2 (Fin q → ι) | permVec σ v ∈
      closure ((Submodule.span ℂ S : Submodule ℂ (Ell2 (Fin q → ι))) : Set (Ell2 (Fin q → ι)))} :=
    isClosed_closure.preimage (permVec_continuous σ)
  refine closure_minimal ?_ hC hf'
  intro v hv
  apply subset_closure
  refine Submodule.span_induction (fun g hg => Submodule.subset_span (hS σ g hg)) ?_ ?_ ?_ hv
  · simp only [SetLike.mem_coe]; rw [permVec_zero']; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    simp only [SetLike.mem_coe] at hx hy ⊢
    rw [permVec_add']; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    simp only [SetLike.mem_coe] at hx ⊢
    rw [permVec_smul']; exact Submodule.smul_mem _ c hx

/-- Bargmann function of a permuted vector. -/
theorem bargmannQ_permVec {n q : ℕ} (σ : Equiv.Perm (Fin q)) (F : Ell2 (Fin q → Fin n → ℕ))
    (z : Fin q → Fin n → ℂ) :
    bargmannQ (permVec σ F) z = bargmannQ F (fun j mu => z (σ.symm j) mu) := by
  unfold bargmannQ bargmannGen
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n → ℕ))).tsum_eq]
  congr 1
  funext y
  rw [permVec_apply]
  have harg : (fun i => (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n → ℕ))) y (σ.symm i)) = y := by
    funext i; simp [Equiv.arrowCongr_apply]
  rw [harg]
  congr 1
  · refine Fintype.prod_equiv (Equiv.prodCongr σ (Equiv.refl (Fin n))) _ _ (fun p => ?_)
    simp [Equiv.arrowCongr_apply]

theorem submatrix_SO {q : ℕ} (O : Matrix (Fin q) (Fin q) ℝ) (hO : O ∈ SOset q)
    (e : Equiv.Perm (Fin q)) : O.submatrix e e ∈ SOset q := by
  unfold SOset at *
  simp only [Set.mem_setOf_eq] at *
  rw [Matrix.mem_specialOrthogonalGroup_iff] at *
  refine ⟨?_, by rw [Matrix.det_submatrix_equiv_self]; exact hO.2⟩
  have h1 : O * O.transpose = 1 := by
    have := hO.1
    rw [Matrix.mem_orthogonalGroup_iff] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [Matrix.mem_orthogonalGroup_iff]
  try simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]

theorem permInv_G0 (n : ℕ) : PermInvariant (testG0q n 2) := by
  apply permInv_closure
  intro σ F hF O hO z
  have hO' := submatrix_SO O hO σ.symm
  rw [bargmannQ_permVec, bargmannQ_permVec]
  have key := hF _ hO' (fun j mu => z (σ.symm j) mu)
  rw [key]
  congr 1
  funext j mu
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [Matrix.submatrix_apply]

theorem onReg_permVec {n q : ℕ} (σ : Equiv.Perm (Fin q)) (F : Ell2 (Fin q → Fin n → ℕ))
    (i : Fin q) (mu : Fin n) (x : Fin q → Fin n → ℕ) :
    onReg i (lower mu) (fun y => permVec σ F y) x =
      onReg (σ i) (lower mu) (fun y => F y) (fun j => x (σ.symm j)) := by
  unfold onReg lower
  simp only [permVec_apply, Equiv.symm_apply_apply]
  have harg : (fun j => Function.update x i (Function.update (x i) mu (x i mu + 1)) (σ.symm j)) =
      Function.update (fun j => x (σ.symm j)) (σ i) (Function.update (x i) mu (x i mu + 1)) := by
    funext j
    by_cases hj : j = σ i
    · subst hj; simp
    · have : σ.symm j ≠ i := fun h => hj (by rw [← h]; simp)
      rw [Function.update_of_ne hj, Function.update_of_ne this]
  rw [harg]

theorem permInv_C (n : ℕ) : PermInvariant (testCq n 2) := by
  apply permInv_closure
  intro σ F hF i j mu x
  rw [onReg_permVec, onReg_permVec]
  exact hF _ _ _ _

end W3F7


namespace W3F7

open GaussFlowTest GaussTesting

section TP
variable {ι : Type*}

theorem summable_norm_mul (f g : Ell2 ι) : Summable (fun i => ‖f i‖ * ‖g i‖) := by
  have hf := (memℓp_two_iff _).1 f.2
  have hg := (memℓp_two_iff _).1 g.2
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((hf.add hg).div_const 2)
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

theorem norm_inner_C (a b : ℂ) : ‖inner ℂ a b‖ = ‖a‖ * ‖b‖ := by
  rw [RCLike.inner_apply', norm_mul, RCLike.norm_conj]

theorem summable_inner_norm (f g : Ell2 ι) : Summable (fun i => ‖inner ℂ (f i) (g i)‖) := by
  refine (summable_norm_mul f g).congr (fun i => ?_)
  rw [norm_inner_C]

theorem prodVec_apply {k : ℕ} (us : Fin k → Ell2 ι) (x : Fin k → ι) :
    prodVec us x = ∏ j, us j (x j) := rfl

theorem inner_prodVec : ∀ (k : ℕ) (us vs : Fin k → Ell2 ι),
    inner ℂ (prodVec us) (prodVec vs) = ∏ c, inner ℂ (us c) (vs c)
  | 0, us, vs => by
    rw [lp.inner_eq_tsum]
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    simp [prodVec_apply]
  | k + 1, us, vs => by
    have ih := inner_prodVec k (fun c => us c.succ) (fun c => vs c.succ)
    rw [Fin.prod_univ_succ, ← ih]
    simp only [lp.inner_eq_tsum]
    rw [tsum_mul_tsum_of_summable_norm (summable_inner_norm _ _) (summable_inner_norm _ _),
      ← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).tsum_eq]
    congr 1
    ext ⟨y, x'⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, prodVec_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    simp only [RCLike.inner_apply', map_mul, map_prod]
    ring

theorem tpow_eq_prodVec (k : ℕ) (ψ : Ell2 ι) : tpow k ψ = prodVec (fun _ => ψ) := rfl

theorem inner_tpow (k : ℕ) (ψ φ : Ell2 ι) : inner ℂ (tpow k ψ) (tpow k φ) = (inner ℂ ψ φ) ^ k := by
  rw [tpow_eq_prodVec, tpow_eq_prodVec, inner_prodVec]
  simp

theorem norm_tpow (k : ℕ) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) : ‖tpow k ψ‖ = 1 := by
  have h := inner_tpow k ψ ψ
  have e1 : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [e1, one_pow] at h
  have h3 : ‖tpow k ψ‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]; simp
  have h4 : 0 ≤ ‖tpow k ψ‖ := norm_nonneg _
  nlinarith

end TP

theorem re_inner_self' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have := @inner_self_eq_norm_sq ℂ _ _ _ _ x
  simpa using this

theorem inner_self_proj {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (t : Ell2 α) :
    inner ℂ t (proj K t) = inner ℂ (proj K t) (proj K t) := by
  have h : inner ℂ (t - proj K t) (proj K t) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_sub_left, sub_eq_zero] at h
  exact h

theorem rejProb_eq {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (ψ : Ell2 ι) :
    rejProb K ψ = 1 - ‖proj K (tpow q ψ)‖ ^ 2 := by
  rw [rejProb, inner_self_proj, re_inner_self']

theorem pyth {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (t : Ell2 α) :
    ‖t - proj K t‖ ^ 2 = ‖t‖ ^ 2 - ‖proj K t‖ ^ 2 := by
  rw [← re_inner_self', inner_sub_left, inner_sub_right, inner_sub_right, inner_self_proj]
  have h2 : inner ℂ (proj K t) t = inner ℂ (proj K t) (proj K t) := by
    rw [← inner_conj_symm, inner_self_proj, inner_conj_symm]
  rw [h2]
  simp only [Complex.sub_re, re_inner_self']
  ring

/-- a perfectly accepted unit vector is fixed by the projector -/
theorem fix_of_rej0 {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (g : Ell2 ι)
    (hg : ‖g‖ = 1) (h0 : rejProb K g = 0) : proj K (tpow q g) = tpow q g := by
  have h1 : ‖proj K (tpow q g)‖ ^ 2 = 1 := by rw [rejProb_eq] at h0; linarith
  have h2 := pyth K (tpow q g)
  rw [h1, norm_tpow q g hg] at h2
  have h3 : ‖tpow q g - proj K (tpow q g)‖ = 0 := by
    have : ‖tpow q g - proj K (tpow q g)‖ ^ 2 = 0 := by rw [h2]; norm_num
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [norm_eq_zero, sub_eq_zero] at h3
  exact h3.symm

/-- the universal upper bound from one perfectly accepted target -/
theorem rej_le {ι : Type*} {q : ℕ} (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι))) (g ψ : Ell2 ι)
    (hg : ‖g‖ = 1) (hfix : proj K (tpow q g) = tpow q g) :
    rejProb K ψ ≤ 1 - ‖inner ℂ g ψ‖ ^ (2 * q) := by
  rw [rejProb_eq]
  have h1 : inner ℂ (tpow q g) (tpow q ψ) = inner ℂ (tpow q g) (proj K (tpow q ψ)) := by
    conv_lhs => rw [← hfix]
    unfold proj
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  have h2 : ‖inner ℂ (tpow q g) (proj K (tpow q ψ))‖ ≤ ‖proj K (tpow q ψ)‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (tpow q g) (proj K (tpow q ψ))
    rwa [norm_tpow q g hg, one_mul] at this
  rw [← h1, inner_tpow, norm_pow] at h2
  have h3 : (‖inner ℂ g ψ‖ ^ q) ^ 2 ≤ ‖proj K (tpow q ψ)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [← pow_mul, mul_comm] at h3
  linarith

theorem distTo_eq_max {α : Type*} (ψ : Ell2 α) (T : Set (Ell2 α)) (g : Ell2 α) (hg : g ∈ T)
    (hmax : ∀ g' ∈ T, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) : distTo ψ T = pdist ψ g := by
  unfold distTo
  apply le_antisymm
  · have hbdd : BddBelow (pdist ψ '' T) := ⟨0, by
      rintro _ ⟨g', _, rfl⟩
      exact Real.sqrt_nonneg _⟩
    exact csInf_le hbdd ⟨g, hg, rfl⟩
  · apply le_csInf (Set.Nonempty.image (pdist ψ) ⟨g, hg⟩)
    rintro _ ⟨g', hg', rfl⟩
    unfold pdist
    apply Real.sqrt_le_sqrt
    have := hmax g' hg'
    nlinarith [norm_nonneg (inner ℂ g' ψ)]

theorem pdist_sq {α : Type*} (ψ g : Ell2 α) (hg : ‖g‖ = 1) (hψ : ‖ψ‖ = 1) :
    pdist ψ g ^ 2 = 1 - ‖inner ℂ g ψ‖ ^ 2 := by
  unfold pdist
  have h := norm_inner_le_norm (𝕜 := ℂ) g ψ
  rw [hg, hψ, one_mul] at h
  exact Real.sq_sqrt (by nlinarith [norm_nonneg (inner ℂ g ψ)])

theorem Uq_pdist {α : Type*} (q : ℕ) (ψ g : Ell2 α) (hg : ‖g‖ = 1) (hψ : ‖ψ‖ = 1) :
    Uq q (pdist ψ g ^ 2) = 1 - ‖inner ℂ g ψ‖ ^ (2 * q) := by
  rw [Uq, pdist_sq ψ g hg hψ, pow_mul]
  ring


theorem cvec_sq (a : ℂ) (k : ℕ) :
    ‖(Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ k / (Real.sqrt k.factorial : ℂ)‖ ^ 2 =
      Real.exp (-‖a‖ ^ 2) * ((‖a‖ ^ 2) ^ k / k.factorial) := by
  have he : Real.exp (-‖a‖ ^ 2 / 2) ^ 2 = Real.exp (-‖a‖ ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hp : (‖a‖ ^ k) ^ 2 = (‖a‖ ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    mul_pow, Real.sq_sqrt (by positivity), he, hp]
  ring

theorem cvec_mem (a : ℂ) : Memℓp (fun k : ℕ => (Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ k /
    (Real.sqrt k.factorial : ℂ)) 2 := by
  refine (memℓp_two_iff _).2 ?_
  simp only [cvec_sq]
  exact (Real.summable_pow_div_factorial _).mul_left _

noncomputable def cvec (a : ℂ) : Ell2 ℕ := ⟨_, cvec_mem a⟩

theorem cvec_apply (a : ℂ) (k : ℕ) :
    cvec a k = (Real.exp (-‖a‖ ^ 2 / 2) : ℂ) * a ^ k / (Real.sqrt k.factorial : ℂ) := rfl

theorem norm_sq_tsum {β : Type*} (f : Ell2 β) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (E := fun _ : β => ℂ) (p := 2)
    (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
  have e : ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  rw [e] at h
  simp only [Real.rpow_natCast] at h
  exact h

theorem cvec_norm (a : ℂ) : ‖cvec a‖ = 1 := by
  have h2 : ‖cvec a‖ ^ 2 = 1 := by
    rw [norm_sq_tsum]
    simp only [cvec_apply, cvec_sq]
    rw [tsum_mul_left]
    have hs := NormedSpace.expSeries_div_hasSum_exp (‖a‖ ^ 2)
    rw [hs.tsum_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    simp
  have := norm_nonneg (cvec a)
  nlinarith [sq_nonneg (‖cvec a‖ - 1)]

theorem coh_eq (n : ℕ) (θ : ℝ) (α : Fin n → ℂ) (ψ : Ell2 (Fin n → ℕ))
    (h : ∀ x, ψ x = Complex.exp (θ * Complex.I) * cohCoeff α x) :
    ψ = Complex.exp (θ * Complex.I) • prodVec (fun j => cvec (α j)) := by
  ext x
  rw [h x, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, prodVec_apply]
  rfl

theorem coh_norm (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ψ ∈ Coh n) : ‖ψ‖ = 1 := by
  obtain ⟨θ, α, h⟩ := hψ
  rw [coh_eq n θ α ψ h, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖prodVec (fun j => cvec (α j))‖ ^ 2 = 1 := by
    rw [← re_inner_self', inner_prodVec]
    have : ∀ j, inner ℂ (cvec (α j)) (cvec (α j)) = 1 := by
      intro j
      rw [inner_self_eq_norm_sq_to_K, cvec_norm]; simp
    simp [this, cvec_norm]
  have := norm_nonneg (prodVec (fun j => cvec (α j)))
  nlinarith [sq_nonneg (‖prodVec (fun j => cvec (α j))‖ - 1)]

end W3F7

namespace W3F7

open GaussFlowTest GaussTesting

theorem distTo_anti' {α : Type*} (ψ : Ell2 α) (C D : Set (Ell2 α)) (hCD : C ⊆ D) (hC : C.Nonempty) :
    distTo ψ D ≤ distTo ψ C := by
  unfold distTo
  have hbdd : BddBelow (pdist ψ '' D) := ⟨0, by
    rintro _ ⟨g', _, rfl⟩
    exact Real.sqrt_nonneg _⟩
  exact csInf_le_csInf hbdd (hC.image _) (Set.image_mono hCD)

theorem distTo_nonneg' {α : Type*} (ψ : Ell2 α) (C : Set (Ell2 α)) : 0 ≤ distTo ψ C := by
  unfold distTo
  apply Real.sInf_nonneg
  rintro _ ⟨g, _, rfl⟩
  exact Real.sqrt_nonneg _

theorem distTo_le_one' {α : Type*} (ψ : Ell2 α) (C : Set (Ell2 α)) (hC : C.Nonempty) :
    distTo ψ C ≤ 1 := by
  obtain ⟨g, hg⟩ := hC
  unfold distTo
  have hbdd : BddBelow (pdist ψ '' C) := ⟨0, by
    rintro _ ⟨g', _, rfl⟩
    exact Real.sqrt_nonneg _⟩
  refine (csInf_le hbdd ⟨g, hg, rfl⟩).trans ?_
  unfold pdist
  rw [Real.sqrt_le_one]
  nlinarith [norm_nonneg (inner ℂ g ψ)]

theorem ellK_mono (κ x y : ℝ) (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ellK κ x ≤ ellK κ y := by
  unfold ellK
  split_ifs with h1 h2 h2
  · nlinarith [mul_nonneg hκ (sub_nonneg.2 hxy), mul_nonneg hκ hx]
  · nlinarith [mul_nonneg hκ (sq_nonneg (2 * x - 1))]
  · exfalso; linarith
  · exact le_rfl

theorem lower_of_D6 (κ R d : ℝ) (hκ : 0 ≤ κ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (h1 : Real.arcsin d ≤ Real.pi / 4 → κ * Real.sin (2 * Real.arcsin d) ^ 2 ≤ R)
    (h2 : Real.pi / 4 ≤ Real.arcsin d → κ ≤ R) : ellK κ (d ^ 2) ≤ R := by
  have hs4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpi : Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hdI : d ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hd1⟩
  unfold ellK
  split_ifs with hx
  · have hle : d ≤ Real.sqrt 2 / 2 := by
      have h0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
      nlinarith [sq_nonneg (d - Real.sqrt 2 / 2), sq_nonneg (d + Real.sqrt 2 / 2)]
    have ha : Real.arcsin d ≤ Real.pi / 4 := by
      rw [Real.arcsin_le_iff_le_sin hdI hpi, hs4]; exact hle
    have := h1 ha
    rw [Real.sin_two_mul, Real.sin_arcsin (by linarith) hd1, Real.cos_arcsin] at this
    have e : (2 * d * Real.sqrt (1 - d ^ 2)) ^ 2 = 4 * (d ^ 2 * (1 - d ^ 2)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]; ring
    rw [e] at this
    linarith
  · have hge : Real.sqrt 2 / 2 ≤ d := by
      have h0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
      push_neg at hx
      nlinarith [sq_nonneg (d - Real.sqrt 2 / 2), sq_nonneg (d + Real.sqrt 2 / 2)]
    have ha : Real.pi / 4 ≤ Real.arcsin d := by
      rw [Real.le_arcsin_iff_sin_le hpi hdI, hs4]; exact hge
    exact h2 ha

end W3F7

namespace W3F7

open GaussFlowTest GaussTesting

def e3 : Fin 3 → (Fin 2 ↪ Fin 3) :=
  ![pairEmb (0 : Fin 3) 1 (by decide), pairEmb (0 : Fin 3) 2 (by decide),
    pairEmb (1 : Fin 3) 2 (by decide)]

theorem mem_range_e3 (i c : Fin 3) : c ∈ Set.range (e3 i) ↔ (e3 i 0 = c ∨ e3 i 1 = c) := by
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem e3_blocks : IsOverlappingBlocks e3 := by
  constructor
  · intro c
    fin_cases c
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩
  · intro i j hij
    simp only [mem_range_e3]
    unfold ExistsUnique
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

theorem overlapAvg_e3 {ι : Type*} (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → ι))) :
    overlapAvg e3 K = (1 / 3 : ℂ) • (proj (placeK (pairEmb (0 : Fin 3) 1 (by decide)) K) +
        proj (placeK (pairEmb (0 : Fin 3) 2 (by decide)) K) +
        proj (placeK (pairEmb (1 : Fin 3) 2 (by decide)) K)) := by
  unfold overlapAvg
  rw [Fin.sum_univ_three]
  congr 1
  norm_num

theorem hgrad_of_D5 {ι : Type*} (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → ι))) (hK : PermInvariant K)
    (β κ : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 2 / 3) (hκ : κ = 1 - 3 / 2 * β)
    (hspec : SpecGap (overlapAvg e3 K) β) :
    ∀ ψ : Ell2 ι, ‖ψ‖ = 1 → 0 < rejProb K ψ → rejProb K ψ < κ →
      ∀ w : Ell2 ι, IsSphereGrad (rejProb K) ψ w →
        4 * ((2 : ℕ) : ℝ) ^ 2 * (rejProb K ψ * (κ - rejProb K ψ)) ≤ ‖w‖ ^ 2 := by
  intro ψ hψ _ _ w hw
  obtain ⟨χ, hχ⟩ := (lemma_D_1 2 (by norm_num) K hK ψ hψ).1
  have h := (theorem_D_5 2 3 3 (by norm_num) (by norm_num) e3 e3_blocks K hK β hβ0
    (by norm_num; linarith) hspec ψ hψ χ hχ).2 w hw
  have e : (1 - ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) * β) = κ := by rw [hκ]; norm_num
  rw [e] at h
  exact h

theorem bvac_norm (n : ℕ) : ‖bvac n‖ = 1 := by
  unfold bvac
  rw [lp.norm_single (by norm_num)]
  simp

theorem vac_proj (n : ℕ) (x : Ell2 (Fin 1 → Fin n → ℕ)) :
    proj ((Submodule.span ℂ {tpow 1 (bvac n)}).closure) x =
      inner ℂ (tpow 1 (bvac n)) x • tpow 1 (bvac n) := by
  have ht : ‖tpow 1 (bvac n)‖ = 1 := norm_tpow 1 _ (bvac_norm n)
  have htt : inner ℂ (tpow 1 (bvac n)) (tpow 1 (bvac n)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ht]; simp
  unfold proj
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · show _ ∈ (Submodule.span ℂ {tpow 1 (bvac n)}).topologicalClosure
    apply Submodule.le_topologicalClosure
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro w hw
    have hw' : w ∈ (Submodule.span ℂ {tpow 1 (bvac n)}).topologicalClosure := hw
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw'
    have hcl : IsClosed {v : Ell2 (Fin 1 → Fin n → ℕ) |
        inner ℂ v (x - inner ℂ (tpow 1 (bvac n)) x • tpow 1 (bvac n)) = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have key : ∀ v ∈ (Submodule.span ℂ {tpow 1 (bvac n)} : Set (Ell2 (Fin 1 → Fin n → ℕ))),
        inner ℂ v (x - inner ℂ (tpow 1 (bvac n)) x • tpow 1 (bvac n)) = 0 := by
      intro v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [inner_smul_left, inner_sub_right, inner_smul_right, htt, mul_one, sub_self, mul_zero]
    have h : inner ℂ w (x - inner ℂ (tpow 1 (bvac n)) x • tpow 1 (bvac n)) = 0 :=
      closure_minimal key hcl hw'
    rw [← inner_conj_symm, h, map_zero]

theorem vac_rej (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) :
    rejProb ((Submodule.span ℂ {tpow 1 (bvac n)}).closure) ψ = 1 - ‖inner ℂ (bvac n) ψ‖ ^ 2 := by
  rw [rejProb_eq, vac_proj, norm_smul, norm_tpow 1 _ (bvac_norm n), mul_one, inner_tpow, pow_one]

theorem vac_dist (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    1 - ‖inner ℂ (bvac n) ψ‖ ^ 2 = distTo ψ (phaseOrbit (bvac n)) ^ 2 := by
  have himg : pdist ψ '' phaseOrbit (bvac n) = {Real.sqrt (1 - ‖inner ℂ (bvac n) ψ‖ ^ 2)} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, ⟨θ, rfl⟩, rfl⟩
      unfold pdist
      rw [inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul]
    · rintro rfl
      refine ⟨bvac n, ⟨0, by simp⟩, rfl⟩
  unfold distTo
  rw [himg, csInf_singleton, Real.sq_sqrt]
  have := norm_inner_le_norm (𝕜 := ℂ) (bvac n) ψ
  rw [bvac_norm, hψ, one_mul] at this
  nlinarith [norm_nonneg (inner ℂ (bvac n) ψ)]

end W3F7

open GaussFlowTest
open GaussTesting Asymptotics

theorem solution (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    ellK (1 / 8) (distTo ψ (Gb0 n) ^ 2) ≤ rejProb (testG0q n 2) ψ ∧
      rejProb (testG0q n 2) ψ ≤ Uq 2 (distTo ψ (Gb0 n) ^ 2) ∧
    ellK (1 / 4) (distTo ψ (Coh n) ^ 2) ≤ rejProb (testCq n 2) ψ ∧
      rejProb (testCq n 2) ψ ≤ Uq 2 (distTo ψ (Coh n) ^ 2) ∧
    rejProb ((Submodule.span ℂ {tpow 1 (bvac n)}).closure) ψ = 1 - ‖inner ℂ (bvac n) ψ‖ ^ 2 ∧
    1 - ‖inner ℂ (bvac n) ψ‖ ^ 2 = distTo ψ (phaseOrbit (bvac n)) ^ 2 := by
  have lowerB : ∀ (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → Fin n → ℕ))) (T : Set (Ell2 (Fin n → ℕ)))
      (κ β : ℝ), PermInvariant K → 0 ≤ β → β < 2 / 3 → κ = 1 - 3 / 2 * β → 0 < κ →
      SpecGap (overlapAvg W3F7.e3 K) β → (zeroSet K).Nonempty → zeroSet K ⊆ T →
      ellK κ (distTo ψ T ^ 2) ≤ rejProb K ψ := by
    intro K T κ β hK hβ0 hβ hκ hκ0 hspec hZ hZT
    have hκ1 : κ ≤ 1 := by rw [hκ]; linarith
    have hD6 := (theorem_D_6 2 le_rfl K hK hZ κ hκ0 hκ1
      (W3F7.hgrad_of_D5 K hK β κ hβ0 hβ hκ hspec)).2 ψ hψ
    have e1 : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by norm_num
    have e2 : thetaT (zeroSet K) ψ = Real.arcsin (distTo ψ (zeroSet K)) := rfl
    rw [e1, e2] at hD6
    simp only [Nat.cast_ofNat] at hD6
    have hdZ0 := W3F7.distTo_nonneg' ψ (zeroSet K)
    have hdZ1 := W3F7.distTo_le_one' ψ (zeroSet K) hZ
    have hlow : ellK κ (distTo ψ (zeroSet K) ^ 2) ≤ rejProb K ψ :=
      W3F7.lower_of_D6 κ _ _ hκ0.le hdZ0 hdZ1 hD6.1 hD6.2
    have hdT : distTo ψ T ≤ distTo ψ (zeroSet K) := W3F7.distTo_anti' ψ (zeroSet K) T hZT hZ
    exact (W3F7.ellK_mono κ _ _ hκ0.le (sq_nonneg _)
      (pow_le_pow_left₀ (W3F7.distTo_nonneg' _ _) hdT 2)).trans hlow
  have hspecG : SpecGap (overlapAvg W3F7.e3 (testG0q n 2)) (7 / 12) := by
    rw [W3F7.overlapAvg_e3]
    exact W3F7.specgap_of_ineq _ _ _ (7 / 12) (by norm_num) (by norm_num)
      (lemma_F_6 n (testG0q n 2) (7 / 12) (Or.inl ⟨rfl, rfl⟩))
  have hspecC : SpecGap (overlapAvg W3F7.e3 (testCq n 2)) (1 / 2) := by
    rw [W3F7.overlapAvg_e3]
    exact W3F7.specgap_of_ineq _ _ _ (1 / 2) (by norm_num) (by norm_num)
      (lemma_F_6 n (testCq n 2) (1 / 2) (Or.inr ⟨rfl, rfl⟩))
  obtain ⟨⟨gc, hgc, hmaxc⟩, ⟨g0, hg0, hmax0⟩, -⟩ := lemma_F_14 n ψ hψ
  have hcomp := (eq_D_101 n 2 le_rfl).1
  have hcompG0 : PerfectlyComplete (testG0q n 2) (Gb0 n) := hcomp.2.2.1
  have hcompC : PerfectlyComplete (testCq n 2) (Coh n) := hcomp.2.2.2.1
  have hg0n : ‖g0‖ = 1 := hg0.1
  have hgcn : ‖gc‖ = 1 := W3F7.coh_norm n gc hgc
  have hZG : (zeroSet (testG0q n 2)).Nonempty := ⟨g0, hg0n, hcompG0 g0 hg0⟩
  have hZC : (zeroSet (testCq n 2)).Nonempty := ⟨gc, hgcn, hcompC gc hgc⟩
  have hZGsub : zeroSet (testG0q n 2) ⊆ Gb0 n := fun g hg => (lemma_F_4 n g hg.1).1 hg.2
  have hZCsub : zeroSet (testCq n 2) ⊆ Coh n := fun g hg => (lemma_F_5 n g hg.1).1 hg.2
  refine ⟨lowerB _ _ (1 / 8) (7 / 12) (W3F7.permInv_G0 n) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hspecG hZG hZGsub, ?_, lowerB _ _ (1 / 4) (1 / 2) (W3F7.permInv_C n)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hspecC hZC hZCsub, ?_,
      W3F7.vac_rej n ψ, W3F7.vac_dist n ψ hψ⟩
  · rw [W3F7.distTo_eq_max ψ (Gb0 n) g0 hg0 hmax0, W3F7.Uq_pdist 2 ψ g0 hg0n hψ]
    exact W3F7.rej_le _ g0 ψ hg0n (W3F7.fix_of_rej0 _ g0 hg0n (hcompG0 g0 hg0))
  · rw [W3F7.distTo_eq_max ψ (Coh n) gc hgc hmaxc, W3F7.Uq_pdist 2 ψ gc hgcn hψ]
    exact W3F7.rej_le _ gc ψ hgcn (W3F7.fix_of_rej0 _ gc hgcn (hcompC gc hgc))
