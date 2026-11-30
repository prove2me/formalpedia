-- Prove2me | solution 1 for ResPCDegreeSize.Main.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:56.545196+00:00
-- url     : https://prove2.me/submissions/318df468-f6c1-4bbc-bfba-fb9164e6aab8

import Mathlib
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_ae.hex_e2.Thm_ResPCDegreeSize_Main_lemma_3_1
import Theorems.hex_28.hex_ef.Thm_ResPCDegreeSize_Main_lemma_3_2
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxL33

open Matrix

lemma rank_sq_map {K : Type*} [Field K] (φ : K →+* K) {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m K) : (S.map φ).rank = S.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form S
  have hVd : IsUnit (V.map φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((isUnit_iff_isUnit_det V).1 hV).map φ
  have hUd : IsUnit (U.map φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((isUnit_iff_isUnit_det U).1 hU).map φ
  have h' : V.map φ * S.map φ * U.map φ = (fromBlocks 1 0 0 0).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    rcases e i with x | x <;> rcases e j with y | y <;>
      simp [Matrix.one_apply, apply_ite φ]
  have e1 : (S.map φ).rank = (V.map φ * S.map φ * U.map φ).rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ hUd, rank_mul_eq_right_of_isUnit_det _ _ hVd]
  have e2 : S.rank = (V * S * U).rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det U).1 hU),
      rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det V).1 hV)]
  rw [e1, e2, h', h]

lemma rank_pad {K : Type*} [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (X : Matrix m n K) :
    (fromRows (1 : Matrix m m K) (0 : Matrix n m K) * X *
      fromCols (0 : Matrix n m K) (1 : Matrix n n K)).rank = X.rank := by
  apply le_antisymm
  · exact le_trans (rank_mul_le_left _ _) (rank_mul_le_right _ _)
  · have : X = fromCols (1 : Matrix m m K) (0 : Matrix m n K) *
        (fromRows (1 : Matrix m m K) (0 : Matrix n m K) * X *
          fromCols (0 : Matrix n m K) (1 : Matrix n n K)) *
        fromRows (0 : Matrix m n K) (1 : Matrix n n K) := by
      have h1 : fromCols (1 : Matrix m m K) (0 : Matrix m n K) *
          fromRows (1 : Matrix m m K) (0 : Matrix n m K) = 1 := by
        rw [fromCols_mul_fromRows]; simp
      have h2 : fromCols (0 : Matrix n m K) (1 : Matrix n n K) *
          fromRows (0 : Matrix m n K) (1 : Matrix n n K) = 1 := by
        rw [fromCols_mul_fromRows]; simp
      calc X = (fromCols (1 : Matrix m m K) (0 : Matrix m n K) *
          fromRows (1 : Matrix m m K) (0 : Matrix n m K)) * X *
          (fromCols (0 : Matrix n m K) (1 : Matrix n n K) *
          fromRows (0 : Matrix m n K) (1 : Matrix n n K)) := by rw [h1, h2]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [this]
    exact le_trans (rank_mul_le_left _ _) (rank_mul_le_right _ _)

lemma rank_map {K : Type*} [Field K] (φ : K →+* K) {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n K) : (A.map φ).rank = A.rank := by
  have hP : (fromRows (1 : Matrix m m K) (0 : Matrix n m K)).map φ =
      fromRows (1 : Matrix m m K) (0 : Matrix n m K) := by
    rw [fromRows_map, Matrix.map_one _ φ.map_zero φ.map_one, Matrix.map_zero _ φ.map_zero]
  have hQ : (fromCols (0 : Matrix n m K) (1 : Matrix n n K)).map φ =
      fromCols (0 : Matrix n m K) (1 : Matrix n n K) := by
    rw [fromCols_map, Matrix.map_one _ φ.map_zero φ.map_one, Matrix.map_zero _ φ.map_zero]
  rw [← rank_pad A, ← rank_pad (A.map φ), ← rank_sq_map φ (fromRows (1 : Matrix m m K) (0 : Matrix n m K) * A *
      fromCols (0 : Matrix n m K) (1 : Matrix n n K)), Matrix.map_mul, Matrix.map_mul, hP, hQ]

lemma lam_indep {p s : ℕ} [Fact p.Prime] (c : Fin s → ZMod p)
    (h : ∑ i, lam p i * algebraMap (ZMod p) (FpLam p s) (c i) = 0) : c = 0 := by
  have e : ∑ i, lam p i * algebraMap (ZMod p) (FpLam p s) (c i) =
      algebraMap (MvPolynomial (Fin s) (ZMod p)) (FpLam p s) (∑ i, X i * C (c i)) := by
    rw [map_sum]; congr 1; funext i
    rw [map_mul, lam, IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial (Fin s) (ZMod p))
      (FpLam p s), MvPolynomial.algebraMap_eq]
  rw [e, ← map_zero (algebraMap (MvPolynomial (Fin s) (ZMod p)) (FpLam p s))] at h
  have h2 := IsFractionRing.injective (MvPolynomial (Fin s) (ZMod p)) (FpLam p s) h
  funext i
  have := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h2
  simp only [coeff_sum, coeff_zero] at this
  simp_rw [mul_comm (X _), C_mul_X_eq_monomial, coeff_monomial] at this
  simpa [Finsupp.single_left_inj one_ne_zero] using this

end ResPCDegreeSize.AuxL33

open ResPCDegreeSize.AuxL33 Matrix in
theorem solution {p s : ℕ} [Fact p.Prime] {U W : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [FiniteDimensional (ZMod p) U]
    [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W]
    (M : Fin s → U →ₗ[ZMod p] W)
    (h16 : LinearMap.ker (mapLam M) ≤ LinearMap.ker (mapLamPow M)) :
    LinearMap.ker (mapLam M) = (⨅ i, LinearMap.ker (M i)).baseChange (FpLam p s) ∧
    Module.finrank (FpLam p s) (LinearMap.range (mapLam M)) =
      Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M)) ∧
    ∃ c : Fin s → ZMod p,
      (1 - 1 / (p : ℝ)) * (Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M)) : ℝ) ≤
        (Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • M i)) : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP (FpLam p s) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (FpLam p s)).injective p
  let φ : (FpLam p s) →+* (FpLam p s) := frobenius (FpLam p s) p
  let bU := Module.finBasis (ZMod p) U
  let bW := Module.finBasis (ZMod p) W
  let BU := Algebra.TensorProduct.basis (FpLam p s) bU
  let BW := Algebra.TensorProduct.basis (FpLam p s) bW
  let N : Fin s → Matrix (Fin (Module.finrank (ZMod p) W)) (Fin (Module.finrank (ZMod p) U))
      (ZMod p) := fun i => LinearMap.toMatrix bU bW (M i)
  have hA : LinearMap.toMatrix BU BW (mapLam M) = matLam N := by
    unfold mapLam matLam
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearEquiv.map_smul, LinearMap.toMatrix_baseChange]
  have hA' : LinearMap.toMatrix BU BW (mapLamPow M) = (matLam N).map φ := by
    unfold mapLamPow matLam
    rw [map_sum]
    simp only [LinearEquiv.map_smul, BU, BW]
    ext j k
    simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [φ, frobenius_def, ← map_pow, ZMod.pow_card]
    have := LinearMap.toMatrix_baseChange (FpLam p s) (M i) bU bW
    rw [this]; rfl
  have hrk : ∀ f : TensorProduct (ZMod p) (FpLam p s) U →ₗ[(FpLam p s)] TensorProduct (ZMod p) (FpLam p s) W,
      Module.finrank (FpLam p s) (LinearMap.range f) = (LinearMap.toMatrix BU BW f).rank := by
    intro f; rw [Matrix.rank_eq_finrank_range_toLin _ BW BU, Matrix.toLin_toMatrix]
  have hrkeq : Module.finrank (FpLam p s) (LinearMap.range (mapLam M)) =
      Module.finrank (FpLam p s) (LinearMap.range (mapLamPow M)) := by
    rw [hrk, hrk, hA, hA', rank_map]
  have hK : LinearMap.ker (mapLam M) = LinearMap.ker (mapLamPow M) := by
    apply Submodule.eq_of_le_of_finrank_eq h16
    have h1 := LinearMap.finrank_range_add_finrank_ker (mapLam M)
    have h2 := LinearMap.finrank_range_add_finrank_ker (mapLamPow M)
    omega
  have hcL : ∀ x, BW.equivFun (mapLam M x) = matLam N *ᵥ BU.equivFun x := by
    intro x; rw [← hA]
    simp only [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  have hcP : ∀ x, BW.equivFun (mapLamPow M x) = (matLam N).map φ *ᵥ BU.equivFun x := by
    intro x; rw [← hA']
    simp only [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  set K := LinearMap.ker (mapLam M) with hKdef
  set Kc : Submodule (FpLam p s) (Fin (Module.finrank (ZMod p) U) → (FpLam p s)) :=
    K.map (BU.equivFun : TensorProduct (ZMod p) (FpLam p s) U →ₗ[(FpLam p s)] _) with hKc
  have hclosed : ∀ v ∈ Kc, (fun j => v j ^ p) ∈ Kc := by
    rintro v ⟨x, hx, rfl⟩
    refine ⟨BU.equivFun.symm (fun j => BU.equivFun x j ^ p), ?_,
      LinearEquiv.apply_symm_apply BU.equivFun _⟩
    have hx : x ∈ LinearMap.ker (mapLam M) := hx
    show _ ∈ LinearMap.ker (mapLam M)
    rw [← hKdef, hK, LinearMap.mem_ker]
    apply BW.equivFun.injective
    rw [hcP, map_zero, LinearEquiv.apply_symm_apply]
    have hx0 : matLam N *ᵥ BU.equivFun x = 0 := by
      rw [← hcL, LinearMap.mem_ker.mp hx, map_zero]
    funext i
    have := RingHom.map_mulVec φ (matLam N) (BU.equivFun x) i
    rw [hx0] at this
    simp only [Pi.zero_apply, map_zero] at this
    rw [Pi.zero_apply, this]
    rfl
  have hKspan := lemma_3_2 (p := p) Kc hclosed
  set B := ⨅ i, LinearMap.ker (M i) with hB
  have hmapLam1 : ∀ u : U, mapLam M ((1 : (FpLam p s)) ⊗ₜ u) = ∑ i, lam p i • ((1 : (FpLam p s)) ⊗ₜ M i u) := by
    intro u
    simp [mapLam, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul]
  have hle1 : K ≤ B.baseChange (FpLam p s) := by
    intro x hx
    have hv : BU.equivFun x ∈ Kc := ⟨x, hx, rfl⟩
    rw [hKspan] at hv
    have hspan : Submodule.span (FpLam p s) {v : Fin (Module.finrank (ZMod p) U) → (FpLam p s) | v ∈ Kc ∧
        ∀ j, v j ∈ Set.range (algebraMap (ZMod p) (FpLam p s))} ≤
        (B.baseChange (FpLam p s)).map (BU.equivFun : TensorProduct (ZMod p) (FpLam p s) U →ₗ[(FpLam p s)] _) := by
      rw [Submodule.span_le]
      rintro v ⟨⟨x', hx', hx'v⟩, hrat⟩
      choose w hw using hrat
      set u := bU.equivFun.symm w with hu
      have hrepr : ∀ j, bU.repr u j = w j := by
        intro j; rw [← bU.equivFun_apply, hu, LinearEquiv.apply_symm_apply]
      have hv1 : BU.equivFun ((1 : (FpLam p s)) ⊗ₜ u) = v := by
        funext j
        simp only [BU, Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul,
          one_smul, Finsupp.mapRange_apply, hrepr, hw]
      have hx'1 : x' = (1 : (FpLam p s)) ⊗ₜ u := by
        apply BU.equivFun.injective; rw [hv1]; exact hx'v
      have hzero : mapLam M ((1 : (FpLam p s)) ⊗ₜ u) = 0 := by
        rw [← hx'1]; exact LinearMap.mem_ker.mp hx'
      have huB : u ∈ B := by
        rw [hB, Submodule.mem_iInf]
        intro i
        rw [LinearMap.mem_ker]
        apply bW.repr.injective
        rw [map_zero]
        ext j
        have hcoord := congrArg (fun y => BW.repr y j) hzero
        simp only [hmapLam1, map_sum, map_smul, BW, Algebra.TensorProduct.basis_repr_tmul,
          one_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          Finsupp.mapRange_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoord
        have := congrFun (lam_indep (fun i => bW.repr (M i u) j) hcoord) i
        simpa using this
      exact ⟨(1 : (FpLam p s)) ⊗ₜ u, Submodule.tmul_mem_baseChange_of_mem 1 huB, hv1⟩
    obtain ⟨y, hy, hyx⟩ := hspan hv
    have : y = x := BU.equivFun.injective hyx
    rw [← this]; exact hy
  have hle2 : B.baseChange (FpLam p s) ≤ K := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    simp only [SetLike.mem_coe, hKdef, LinearMap.mem_ker, TensorProduct.mk_apply, hmapLam1]
    have : ∀ i, M i u = 0 := by
      intro i
      have := (Submodule.mem_iInf _).mp hu i
      exact LinearMap.mem_ker.mp this
    simp [this]
  have hKeq : K = B.baseChange (FpLam p s) := le_antisymm hle1 hle2
  -- (18)
  have hfinB : Module.finrank (FpLam p s) (B.baseChange (FpLam p s)) = Module.finrank (ZMod p) B := by
    rw [Submodule.baseChange, LinearMap.finrank_range_of_inj, Module.finrank_baseChange]
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap B.subtype B.injective_subtype
  have h18 : Module.finrank (FpLam p s) (LinearMap.range (mapLam M)) =
      Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (mapLam M)
    have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi M)
    rw [← hKdef, hKeq, hfinB, Module.finrank_baseChange] at h1
    rw [LinearMap.ker_pi, ← hB] at h2
    omega
  refine ⟨hKeq, h18, ?_⟩
  -- (19)
  have h31 := lemma_3_1 N
  have hmat : (matLam N).rank = Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M)) := by
    rw [← hA, ← hrk, h18]
  have hr2 : ∀ c : Fin s → ZMod p, (∑ i, c i • N i).rank =
      Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • M i)) := by
    intro c
    have : ∑ i, c i • N i = LinearMap.toMatrix bU bW (∑ i, c i • M i) := by
      simp [N, map_sum, map_smul]
    rw [this, Matrix.rank_eq_finrank_range_toLin _ bW bU, Matrix.toLin_toMatrix]
  rw [hmat] at h31
  simp only [hr2] at h31
  by_contra hcon
  push Not at hcon
  set X := (1 - 1 / (p : ℝ)) *
    (Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi M)) : ℝ) with hX
  have hsum : ∑ c : Fin s → ZMod p,
      (Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • M i)) : ℝ) <
      ∑ _c : Fin s → ZMod p, X :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hcon c
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < (p : ℝ) ^ s := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have : (∑ c : Fin s → ZMod p,
      (Module.finrank (ZMod p) (LinearMap.range (∑ i, c i • M i)) : ℝ)) / (p : ℝ) ^ s < X := by
    rw [div_lt_iff₀ hpos]; push_cast at hsum; linarith
  linarith
