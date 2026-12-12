-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P12.corollary_4_7
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T07:29:56.807132+00:00
-- url     : https://prove2.me/submissions/75d11c1a-0ef2-4c55-9c64-71df3e1124ea

import Definitions.hex_f9.hex_f1.Def_QAlgorithms_Papers_Independent_Support50_P12
import Theorems.hex_13.hex_57.Thm_QAlgorithms_Papers_Independent_Support50_P12_proposition_2_2
import Theorems.hex_7d.hex_a0.Thm_QAlgorithms_Papers_Independent_Support50_P12_corollary_2_3
import Theorems.hex_02.hex_2b.Thm_QAlgorithms_Papers_Independent_Support50_P12_corollary_2_5
import Theorems.hex_39.hex_8b.Thm_TroppMatrixConcentration_ch8_jensen_isometric_compression
import Theorems.hex_7e.hex_36.Thm_TroppMatrixConcentration_ch8_perspective_sqrt_normalization

noncomputable section

open Filter Matrix Set TroppMatrixConcentration
open QAlgorithms.Papers.Independent.Support50.P12
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P28 (tr)
open QAlgorithms.Papers.Independent.Frontier18.P17 (hs)
open QAlgorithms.Papers.Independent.Next46.P23 (Supports)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms (spectralProjector eigenProjection)
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Kronecker Topology
  MatrixOrder Matrix.Norms.L2Operator

namespace FDivConvexity

variable {I : Type} [Fintype I] [DecidableEq I]

/-! The spectral projection identities below are adapted from the proof of Corollary 2.5. -/

/-- indicator -/
private def ind (l : ℝ) (x : ℝ) : ℝ := if x = l then 1 else 0

private theorem cont (X : Mat I) (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ X) :=
  X.finite_real_spectrum.continuousOn g

private theorem cmul (X : Mat I) (f g : ℝ → ℝ) : cfc f X * cfc g X = cfc (fun x => f x * g x) X :=
  (cfc_mul f g X (cont X f) (cont X g)).symm

private theorem toCLM_eq (X : Mat I) :
    ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) X : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
      EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) = Matrix.toEuclideanLin X :=
  Matrix.coe_toEuclideanCLM_eq_toEuclideanLin X

private theorem algebraMap_eq (l : ℝ) : (algebraMap ℝ (Mat I) l) = (l : ℂ) • (1 : Mat I) := by
  rw [Algebra.algebraMap_eq_smul_one]; rfl

private theorem proj_eq_cfc (H : Mat I) (hH : H.IsHermitian) (l : ℝ) :
    spectralProjector H l = cfc (ind l) H := by
  have hsa : IsSelfAdjoint H := hH
  set P := cfc (ind l) H with hPdef
  set φ := (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
  set T := φ H
  set p := φ P
  have hPP : P * P = P := by
    rw [hPdef, cmul]; congr 1; funext x; unfold ind; split_ifs <;> simp
  have hPsa : IsSelfAdjoint P := cfc_predicate _ _
  have hstar : IsStarProjection p := ⟨by
      show p * p = p
      rw [← map_mul, hPP], by
      show star p = p
      rw [← map_star, hPsa.star_eq]⟩
  have h1 : (H - (l : ℂ) • 1) * P = 0 := by
    have : H - (l : ℂ) • 1 = cfc (fun x => x - l) H := by
      rw [cfc_sub (fun x => x) (fun _ => l) H, cfc_id' ℝ H, cfc_const l H, algebraMap_eq]
    rw [this, hPdef, cmul]
    rw [← cfc_zero ℝ H]; congr 1; funext x; unfold ind; split_ifs with h <;> simp [h]
  have h2 : 1 - P = cfc (fun x => if x = l then 0 else (x - l)⁻¹) H * (H - (l : ℂ) • 1) := by
    have : H - (l : ℂ) • 1 = cfc (fun x => x - l) H := by
      rw [cfc_sub (fun x => x) (fun _ => l) H, cfc_id' ℝ H, cfc_const l H, algebraMap_eq]
    rw [this, cmul, hPdef, ← cfc_one ℝ H, ← cfc_sub (1 : ℝ → ℝ) (ind l) H (cont _ _) (cont _ _)]
    congr 1; funext x; unfold ind; split_ifs with h
    · simp
    · have : x - l ≠ 0 := sub_ne_zero.mpr h
      simp [this]
  have hT : φ (H - (l : ℂ) • 1) = T - (l : ℂ) • 1 := by
    rw [map_sub, map_smul, map_one]
  have hrange : LinearMap.range (p : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) =
      Module.End.eigenspace (T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) (l : ℂ) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      have := congrArg (fun M => φ M w) h1
      simp only [map_mul, map_zero, hT] at this
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.zero_apply, sub_eq_zero] at this
      exact this
    · intro hv
      refine ⟨v, ?_⟩
      have := congrArg (fun M => φ M v) h2
      simp only [map_mul, map_sub, map_one, hT] at this
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at this
      change T v = (l:ℂ) • v at hv
      rw [hv, sub_self, map_zero, sub_eq_zero] at this
      exact this.symm
  obtain ⟨_, hp⟩ := _root_.isStarProjection_iff_eq_starProjection_range.mp hstar
  unfold spectralProjector eigenProjection
  have hK : (⨆ μ ∈ ({(l : ℂ)} : Set ℂ), Module.End.eigenspace (T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) μ)
      = LinearMap.range (p : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) := by
    rw [hrange]; simp
  have : (⨆ μ ∈ ({(l : ℂ)} : Set ℂ), Module.End.eigenspace (T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) μ).starProjection = p := by
    rw [hp]; congr 1
  rw [this, toCLM_eq]; exact LinearEquiv.symm_apply_apply _ _



private theorem mem_spec (X : Mat I) (hX : X.IsHermitian) (x : ℝ) : x ∈ spec X ↔ x ∈ spectrum ℝ X := by
  rw [hX.spectrum_real_eq_range_eigenvalues]
  simp [spec, hX]


omit [DecidableEq I] in
private theorem hs_eq (X Y : Mat I) : hs X Y = (Xᴴ * Y).trace := by
  unfold hs QAlgorithms.Papers.Independent.Frontier18.P17.res
  rw [PiLp.inner_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]; rfl


private theorem one_sub_supp (B : Mat I) (hB : B.IsHermitian) : 1 - supp B = cfc (ind 0) B := by
  have hsa : IsSelfAdjoint B := hB
  unfold supp supportPower
  rw [← cfc_one ℝ B, ← cfc_sub (1 : ℝ → ℝ) _ B (cont _ _) (cont _ _)]
  congr 1; funext x; unfold ind; split_ifs with h <;> simp



private theorem ereal_top (ω : EReal) (r k : ℝ) (hk : 0 ≤ k) (h : (r : EReal) + ω * k = ⊤) : ω = ⊤ := by
  induction ω using EReal.rec with
  | bot =>
    rcases hk.eq_or_lt with h0 | h0
    · subst h0; simp at h
    · rw [EReal.bot_mul_coe_of_pos h0] at h; simp at h
  | coe x =>
    have h' : ((r + x * k : ℝ) : EReal) = ⊤ := by push_cast; exact h
    exact absurd h' (EReal.coe_ne_top _)
  | top => rfl

private theorem ereal_bot (ω : EReal) (r k : ℝ) (hk : 0 ≤ k) (h : (r : EReal) + ω * k = ⊥) : ω = ⊥ := by
  induction ω using EReal.rec with
  | bot => rfl
  | coe x =>
    have h' : ((r + x * k : ℝ) : EReal) = ⊥ := by push_cast; exact h
    exact absurd h' (EReal.coe_ne_bot _)
  | top =>
    rcases hk.eq_or_lt with h0 | h0
    · subst h0; simp at h
    · rw [EReal.top_mul_coe_of_pos h0] at h; simp at h


private theorem proj_sum (A : Mat I) (hA : A.IsHermitian) :
    ∑ a ∈ spec A, spectralProjector A a = 1 := by
  have hsa : IsSelfAdjoint A := hA
  have h1 : (1 : Mat I) = cfc (∑ a ∈ spec A, ind a) A := by
    rw [← cfc_one ℝ A]
    apply cfc_congr
    intro x hx
    rw [← mem_spec A hA] at hx
    simp only [Finset.sum_apply, ind, Pi.one_apply]
    rw [Finset.sum_ite_eq]; simp [hx]
  rw [h1, cfc_sum _ A _ (fun _ _ => cont _ _)]
  exact Finset.sum_congr rfl fun a _ => proj_eq_cfc A hA a

private theorem cfc_times_eigenmatrix {M P : Mat I} (hM : M.IsHermitian)
    {a : ℝ} (h : M * P = a • P) (f : ℝ → ℝ) : cfc f M * P = f a • P := by
  let S := insert a (spectrum ℝ M)
  have hS : S.Finite := M.finite_real_spectrum.insert _
  let p := Lagrange.interpolate hS.toFinset id f
  have hf : Set.EqOn p.eval f S := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) (hS.mem_toFinset.mpr hx)
  rw [← hf (Set.mem_insert a _), ← cfc_congr (hf.mono (Set.subset_insert _ _)),
    cfc_polynomial _ _ hM.isSelfAdjoint]
  have hp (n : ℕ) : M ^ n * P = a ^ n • P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ, mul_assoc, ih, Matrix.mul_smul, h, smul_smul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq, add_smul, Polynomial.eval_add]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mul_assoc, hp, smul_smul]
    simp only [Polynomial.eval_monomial]

private theorem cfc_on_proj {M : Mat I} (hM : M.IsHermitian) (a : ℝ) (f : ℝ → ℝ) :
    cfc f M * spectralProjector M a = f a • spectralProjector M a := by
  rw [proj_eq_cfc M hM, cmul, ← cfc_const_mul _ _ _ (cont _ _)]
  congr 1
  funext x
  by_cases hx : x = a <;> simp [ind, hx]

private theorem proj_on_cfc {M : Mat I} (hM : M.IsHermitian) (a : ℝ) (f : ℝ → ℝ) :
    spectralProjector M a * cfc f M = f a • spectralProjector M a := by
  rw [proj_eq_cfc M hM]
  rw [(cfc_commute_cfc (ind a) f M).eq, ← proj_eq_cfc M hM]
  exact cfc_on_proj hM a f

private def root (B : Mat I) : Mat I := cfc Real.sqrt B
private def invRoot (B : Mat I) : Mat I := cfc (fun x => (Real.sqrt x)⁻¹) B
private def relMod (A B : Mat I) : Mat (I × I) := (invRoot B * invRoot B)ᵀ ⊗ₖ A

private theorem root_eq_supportPower (B : Mat I) : root B = supportPower B (1 / 2) := by
  unfold root supportPower
  congr 1
  funext x
  by_cases h : x = 0
  · simp [h]
  · simp [h, Real.sqrt_eq_rpow]

private theorem relMod_psd {A B : Mat I} (hA : A.PosSemidef) : (relMod A B).PosSemidef := by
  unfold relMod
  have hSq : (invRoot B * invRoot B).PosSemidef := by
    have hH : (invRoot B)ᴴ = invRoot B := (cfc_predicate _ _ : IsSelfAdjoint _).star_eq
    simpa only [hH] using posSemidef_conjTranspose_mul_self (invRoot B)
  exact hSq.transpose.kronecker hA

private theorem spec_pos {B : Mat I} (hB : B.PosDef) {b : ℝ} (hb : b ∈ spec B) : 0 < b := by
  rw [mem_spec B hB.isHermitian, hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hb
  obtain ⟨j, rfl⟩ := hb
  exact hB.eigenvalues_pos j

private theorem relMod_eigen {A B : Mat I} (hA : A.IsHermitian) (hB : B.PosDef)
    (a b : ℝ) (hb : b ∈ spec B) :
    relMod A B * ((spectralProjector B b)ᵀ ⊗ₖ spectralProjector A a) =
      (a / b : ℝ) • ((spectralProjector B b)ᵀ ⊗ₖ spectralProjector A a) := by
  have hR : spectralProjector B b * invRoot B = (Real.sqrt b)⁻¹ • spectralProjector B b :=
    proj_on_cfc hB.isHermitian b _
  have hRB : spectralProjector B b * (invRoot B * invRoot B) = b⁻¹ • spectralProjector B b := by
    rw [← mul_assoc, hR, smul_mul_assoc, hR, smul_smul, ← mul_inv, Real.mul_self_sqrt (spec_pos hB hb).le]
  have hAP : A * spectralProjector A a = a • spectralProjector A a := by
    have h := cfc_on_proj hA a id
    change cfc (fun x : ℝ => x) A * _ = _ at h
    rwa [cfc_id' ℝ A hA.isSelfAdjoint] at h
  rw [relMod, ← mul_kronecker_mul, ← transpose_mul, hRB, hAP, transpose_smul,
    smul_kronecker, kronecker_smul, smul_smul, mul_comm, div_eq_mul_inv]

private theorem modular_as_cfc {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosDef)
    (f : ℝ → ℝ) (Z : Mat I) : (cfc f (relMod A B)) *ᵥ Z.vec = (modular f A B Z).vec := by
  let P := fun a b => (spectralProjector B b)ᵀ ⊗ₖ spectralProjector A a
  have hsum : ∑ a ∈ spec A, ∑ b ∈ spec B, P a b = 1 := by
    have hBT : ∑ b ∈ spec B, (spectralProjector B b)ᵀ = 1 := by
      rw [← transpose_sum, proj_sum B hB.isHermitian, transpose_one]
    calc
      _ = ∑ a ∈ spec A, (1 : Mat I) ⊗ₖ spectralProjector A a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hBT]
        let tensor : Mat I →ₗ[ℂ] Mat I →ₗ[ℂ] Mat (I × I) := kroneckerBilinear
        exact (map_sum (tensor.flip (spectralProjector A a)) _ _).symm
      _ = (1 : Mat I) ⊗ₖ (∑ a ∈ spec A, spectralProjector A a) :=
        (map_sum (kroneckerBilinear (R := ℂ) (1 : Mat I) : Mat I →ₗ[ℂ] Mat (I × I)) _ _).symm
      _ = 1 := by rw [proj_sum A hA.isHermitian, one_kronecker_one]
  have hcalc : cfc f (relMod A B) = ∑ a ∈ spec A, ∑ b ∈ spec B, (f (a / b) : ℝ) • P a b := by
    calc
      _ = cfc f (relMod A B) * (∑ a ∈ spec A, ∑ b ∈ spec B, P a b) := by rw [hsum, mul_one]
      _ = _ := by
        simp only [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
        exact cfc_times_eigenmatrix (relMod_psd (B := B) hA).isHermitian
          (relMod_eigen hA.isHermitian hB a b hb) f
  rw [hcalc, modular, Matrix.vec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.vec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.smul_mulVec, P, Matrix.kronecker_mulVec_vec, transpose_transpose,
    Matrix.vec_smul, ← Complex.coe_algebraMap, algebraMap_smul]

private def quadratic (M : Mat I) (v : I → ℂ) : ℝ := (star v ⬝ᵥ M *ᵥ v).re

private theorem quasi_as_quadratic {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosDef)
    (f : ℝ → ℝ) : quasi f A B = quadratic (cfc f (relMod A B)) (root B).vec := by
  rw [quadratic, modular_as_cfc hA hB, Matrix.star_vec_dotProduct_vec, quasi, hs_eq,
    root_eq_supportPower]

/-! Isometric compression of two relative modular operators. -/

private theorem spectrum_Ici_of_psd {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (ha : A.PosSemidef) : spectrum ℝ A ⊆ Ici 0 := by
  rw [ha.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩
  exact ha.eigenvalues_nonneg i

private theorem psd_of_spectrum_Ici {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (ha : A.IsHermitian) (hs : spectrum ℝ A ⊆ Ici 0) : A.PosSemidef := by
  rw [ha.posSemidef_iff_eigenvalues_nonneg]
  intro i
  apply hs
  rw [ha.spectrum_real_eq_range_eigenvalues]
  exact mem_range_self _

private def fromBlocksHom {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ × Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_mul' p q := by
    simp [fromBlocks_multiply]
  map_zero' := fromBlocks_zero
  map_add' p q := by
    change fromBlocks (p.1 + q.1) 0 0 (p.2 + q.2) = fromBlocks p.1 0 0 p.2 + fromBlocks q.1 0 0 q.2
    rw [fromBlocks_add, zero_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change fromBlocks (c • (1 : Matrix n n ℂ)) 0 0 (c • (1 : Matrix n n ℂ)) = c • 1
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  map_star' p := by
    simp [star_eq_conjTranspose, fromBlocks_conjTranspose]

private theorem isHermitian_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (fromBlocks A 0 0 B).IsHermitian := by
  change (fromBlocks A 0 0 B)ᴴ = _
  simp [fromBlocks_conjTranspose, ha.eq, hb.eq]

private theorem psd_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  obtain ⟨a, ha'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨b, hb'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  change (fromBlocksHom (A,B)).PosSemidef
  rw [ha', hb']
  convert posSemidef_conjTranspose_mul_self (fromBlocksHom (a,b)) using 1
  change fromBlocksHom (star (a,b) * (a,b)) = _
  rw [map_mul, map_star]
  rfl

private theorem cfc_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    (g : ℝ → ℝ) {A B : Matrix n n ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    cfc g (fromBlocks A 0 0 B) = fromBlocks (cfc g A) 0 0 (cfc g B) := by
  let S := spectrum ℝ A ∪ spectrum ℝ B ∪ spectrum ℝ (fromBlocks A 0 0 B)
  have hS : S.Finite := (A.finite_real_spectrum.union B.finite_real_spectrum).union
    (fromBlocks A 0 0 B).finite_real_spectrum
  let p := Lagrange.interpolate hS.toFinset id g
  have h_agree : Set.EqOn p.eval g S := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node g (fun _ _ _ _ h => h) (hS.mem_toFinset.mpr hx)
  rw [← cfc_congr (h_agree.mono (subset_union_right (s := spectrum ℝ A ∪ spectrum ℝ B))),
    ← cfc_congr (h_agree.mono (subset_union_left.trans subset_union_left)),
    ← cfc_congr (h_agree.mono (subset_union_right.trans subset_union_left)),
    cfc_polynomial _ _ (isHermitian_fromBlocks ha.1 hb.1).isSelfAdjoint,
    cfc_polynomial _ _ ha.1.isSelfAdjoint, cfc_polynomial _ _ hb.1.isSelfAdjoint]
  let φ := (fromBlocksHom (n := n)).restrictScalars ℝ
  have hm := Polynomial.aeval_algHom_apply (StarAlgHom.toAlgHom φ) (A,B) p
  have hp := Polynomial.aeval_prod_apply (A,B) p
  rw [hp] at hm
  exact hm

private def vertical {n : Type*} (K L : Matrix n n ℂ) : Matrix (n ⊕ n) n ℂ :=
  Matrix.of fun i j => Sum.elim (K · j) (L · j) i

private theorem vertical_compression {n : Type*} [Fintype n] [DecidableEq n]
    (K L A B : Matrix n n ℂ) :
    (vertical K L)ᴴ * fromBlocks A 0 0 B * vertical K L = Kᴴ * A * K + Lᴴ * B * L := by
  ext i j
  simp [vertical, mul_apply, Fintype.sum_sum_type, Finset.sum_mul]

private theorem operatorConvexOn {f : ℝ → ℝ} (hf : SemidefiniteOperatorConvex f) :
    ch8_operatorConvexOn (Ici 0) f := by
  refine ⟨convex_Ici _, ?_⟩
  intro n _ A B hA hB hAs hBs t ht₀ ht₁
  have h := hf n A B (psd_of_spectrum_Ici hA hAs) (psd_of_spectrum_Ici hB hBs) t ⟨ht₀, ht₁⟩
  unfold QAlgorithms.Papers.Independent.Dependency50.P28.LE at h
  simpa only [loewnerLE, ch8_matrixFunction, ← Complex.coe_algebraMap, algebraMap_smul] using h

private theorem quadratic_conj {n m : Type} [Fintype n] [Fintype m] [DecidableEq m]
    (K : Matrix n m ℂ) (A : Mat n) (v : m → ℂ) :
    quadratic (Kᴴ * A * K) v = quadratic A (K *ᵥ v) := by
  unfold quadratic
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

omit [DecidableEq I] in
private theorem quadratic_add (A B : Mat I) (v : I → ℂ) :
    quadratic (A + B) v = quadratic A v + quadratic B v := by
  simp only [quadratic, add_mulVec, dotProduct_add, Complex.add_re]

omit [DecidableEq I] in
private theorem quadratic_mono {A B : Mat I} (h : loewnerLE A B) (v : I → ℂ) :
    quadratic A v ≤ quadratic B v := by
  have hh := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  simpa only [quadratic, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using hh

private theorem root_data [Nonempty I] {B : Mat I} (hB : B.PosDef) :
    (root B)ᴴ = root B ∧ (invRoot B)ᴴ = invRoot B ∧ root B * root B = B ∧
      invRoot B * root B = 1 ∧ root B * invRoot B = 1 := by
  obtain ⟨hS, hR, hSq, hRS, hSR⟩ := ch8_perspective_sqrt_normalization B hB
  exact ⟨hS.eq, hR.eq, hSq, hRS, hSR⟩

private def compress (B C : Mat I) : Mat (I × I) := (invRoot B * root C)ᵀ ⊗ₖ (1 : Mat I)

private theorem compress_adjoint [Nonempty I] {B C : Mat I} (hB : B.PosDef) (hC : C.PosDef) :
    (compress B C)ᴴ = (root C * invRoot B)ᵀ ⊗ₖ (1 : Mat I) := by
  rw [compress, conjTranspose_kronecker, conjTranspose_transpose_eq_transpose_conjTranspose,
    conjTranspose_mul, (root_data hC).1, (root_data hB).2.1, conjTranspose_one]

private theorem compress_norm [Nonempty I] {B C : Mat I} (hB : B.PosDef) (hC : C.PosDef) :
    (compress B C)ᴴ * compress B C = (invRoot B * C * invRoot B)ᵀ ⊗ₖ (1 : Mat I) := by
  rw [compress_adjoint hB hC, compress, ← mul_kronecker_mul, mul_one, ← transpose_mul]
  congr 2
  calc
    _ = invRoot B * (root C * root C) * invRoot B := by simp only [mul_assoc]
    _ = _ := by rw [(root_data hC).2.2.1]

private theorem compress_relMod [Nonempty I] (A : Mat I) {B C : Mat I} (hB : B.PosDef) (hC : C.PosDef) :
    (compress B C)ᴴ * relMod A C * compress B C = relMod A B := by
  have hSR := (root_data hC).2.2.2.2
  have hRS := (root_data hC).2.2.2.1
  rw [compress_adjoint hB hC, relMod, compress, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, mul_one, ← transpose_mul, ← transpose_mul, relMod]
  congr 2
  calc
    _ = invRoot B * (root C * invRoot C) * (invRoot C * root C) * invRoot B := by
      simp only [mul_assoc]
    _ = _ := by rw [hSR, hRS, mul_one, mul_one]

private theorem compress_vec [Nonempty I] {B C : Mat I} (hB : B.PosDef) :
    compress B C *ᵥ (root B).vec = (root C).vec := by
  rw [compress, kronecker_mulVec_vec, transpose_transpose, one_mul, ← mul_assoc,
    (root_data hB).2.2.2.2, one_mul]

private theorem quasi_add [Nonempty I] (f : ℝ → ℝ) (hf : SemidefiniteOperatorConvex f)
    {A₁ A₂ B₁ B₂ : Mat I} (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    quasi f (A₁ + A₂) (B₁ + B₂) ≤ quasi f A₁ B₁ + quasi f A₂ B₂ := by
  let B := B₁ + B₂
  have hB : B.PosDef := hB₁.add hB₂
  let K₁ := compress B B₁
  let K₂ := compress B B₂
  let K := vertical K₁ K₂
  have hK : Kᴴ * K = 1 := by
    have hSum : K₁ᴴ * K₁ + K₂ᴴ * K₂ = 1 := by
      change (compress B B₁)ᴴ * compress B B₁ + (compress B B₂)ᴴ * compress B B₂ = 1
      rw [compress_norm hB hB₁, compress_norm hB hB₂, ← add_kronecker, ← transpose_add,
        ← add_mul, ← mul_add]
      change (invRoot B * B * invRoot B)ᵀ ⊗ₖ (1 : Mat I) = 1
      have he : invRoot B * B * invRoot B = 1 := by
        conv_lhs => arg 1; arg 2; rw [← (root_data hB).2.2.1]
        rw [← mul_assoc, (root_data hB).2.2.2.1, one_mul, (root_data hB).2.2.2.2]
      rw [he, transpose_one, one_kronecker_one]
    calc
      _ = Kᴴ * fromBlocks (1 : Mat (I × I)) 0 0 (1 : Mat (I × I)) * K := by
        simp only [fromBlocks_one, Matrix.mul_one]
      _ = _ := by rw [vertical_compression, mul_one, mul_one, hSum]
  let T₁ := relMod A₁ B₁
  let T₂ := relMod A₂ B₂
  have hT₁ : T₁.PosSemidef := relMod_psd hA₁
  have hT₂ : T₂.PosSemidef := relMod_psd hA₂
  have hT := psd_fromBlocks hT₁ hT₂
  have hj := ch8_jensen_isometric_compression (Ici 0) f (operatorConvexOn hf)
    (fromBlocks T₁ 0 0 T₂) hT.isHermitian (spectrum_Ici_of_psd hT) K hK
  have hcompress : Kᴴ * fromBlocks T₁ 0 0 T₂ * K = relMod (A₁ + A₂) B := by
    rw [vertical_compression]
    change (compress B B₁)ᴴ * relMod A₁ B₁ * compress B B₁ +
      (compress B B₂)ᴴ * relMod A₂ B₂ * compress B B₂ = _
    rw [compress_relMod A₁ hB hB₁, compress_relMod A₂ hB hB₂]
    exact (kronecker_add _ _ _).symm
  unfold ch8_matrixFunction at hj
  rw [hcompress, cfc_fromBlocks f hT₁ hT₂, vertical_compression] at hj
  rw [quasi_as_quadratic (hA₁.add hA₂) hB, quasi_as_quadratic hA₁ hB₁, quasi_as_quadratic hA₂ hB₂]
  have hq := quadratic_mono hj (root B).vec
  rwa [quadratic_add, quadratic_conj, quadratic_conj,
    show K₁ *ᵥ (root B).vec = (root B₁).vec from compress_vec hB,
    show K₂ *ᵥ (root B).vec = (root B₂).vec from compress_vec hB] at hq

/-! Regularization extends subadditivity to singular second arguments. -/

omit [DecidableEq I] in
private theorem supports_of_pd (A : Mat I) {B : Mat I} (hB : B.PosDef) : Supports A B := by
  intro v hv
  by_cases hz : v = 0
  · simp [hz]
  · have hh := hB.dotProduct_mulVec_pos hz
    simp [hv] at hh

private theorem correction_nonneg {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ tr (A * (1 - supp B)) := by
  let P := cfc (ind 0) B
  have hp : P * P = P := by
    dsimp only [P]
    rw [cmul]
    congr 1
    funext x
    by_cases hx : x = 0 <;> simp [ind, hx]
  have hh : Pᴴ = P := (cfc_predicate _ _ : IsSelfAdjoint _).star_eq
  have hpos := hA.conjTranspose_mul_mul_same P
  rw [hh] at hpos
  have he : (P * A * P).trace = (A * P).trace := by
    rw [Matrix.trace_mul_comm (P * A) P, ← Matrix.mul_assoc, hp, Matrix.trace_mul_comm]
  rw [one_sub_supp B hB.isHermitian]
  change 0 ≤ (A * P).trace.re
  rw [← he]
  exact (Complex.nonneg_iff.mp hpos.trace_nonneg).1

private theorem tendsto_div_regularized [Nonempty I] (f : ℝ → ℝ) (hf : DivergenceGenerator f)
    {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tendsto (fun e : ℝ => div f A (B + (e : ℂ) • 1)) (𝓝[>] 0) (𝓝 (div f A B)) := by
  rw [(corollary_2_3 f hf A B hA hB).1]
  exact (proposition_2_2 f hf A B hA hB).1

private theorem div_add [Nonempty I] (f : ℝ → ℝ) (hf : DivergenceGenerator f)
    (hconv : SemidefiniteOperatorConvex f) {A₁ A₂ B₁ B₂ : Mat I}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) :
    div f (A₁ + A₂) (B₁ + B₂) ≤ div f A₁ B₁ + div f A₂ B₂ := by
  have h₁ := tendsto_div_regularized f hf hA₁ hB₁
  have h₂ := tendsto_div_regularized f hf hA₂ hB₂
  have h₁_eq := (corollary_2_3 f hf A₁ B₁ hA₁ hB₁).1
  have h₂_eq := (corollary_2_3 f hf A₂ B₂ hA₂ hB₂).1
  have hs₁ : ¬ (div f A₁ B₁ = ⊤ ∧ div f A₂ B₂ = ⊥) := by
    rintro ⟨hTop, hBot⟩
    rw [h₁_eq] at hTop
    rw [h₂_eq] at hBot
    have := ereal_top _ _ _ (correction_nonneg hA₁ hB₁) hTop
    have := ereal_bot _ _ _ (correction_nonneg hA₂ hB₂) hBot
    simp_all
  have hs₂ : ¬ (div f A₁ B₁ = ⊥ ∧ div f A₂ B₂ = ⊤) := by
    rintro ⟨hBot, hTop⟩
    rw [h₁_eq] at hBot
    rw [h₂_eq] at hTop
    have := ereal_bot _ _ _ (correction_nonneg hA₁ hB₁) hBot
    have := ereal_top _ _ _ (correction_nonneg hA₂ hB₂) hTop
    simp_all
  have hrhs := (EReal.continuousAt_add (p := (div f A₁ B₁, div f A₂ B₂)) (not_and_or.mp hs₁) (not_and_or.mp hs₂)).tendsto.comp
    (h₁.prodMk_nhds h₂)
  have hparam : Tendsto (fun e : ℝ => e + e) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [add_zero] using hid.add hid
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact add_pos (show (0 : ℝ) < e from he) (show (0 : ℝ) < e from he)
  have hlhs := (tendsto_div_regularized f hf (hA₁.add hA₂) (hB₁.add hB₂)).comp hparam
  apply le_of_tendsto_of_tendsto hlhs hrhs
  filter_upwards [self_mem_nhdsWithin] with e he
  let C₁ := B₁ + (e : ℂ) • (1 : Mat I)
  let C₂ := B₂ + (e : ℂ) • (1 : Mat I)
  have hId : ((e : ℂ) • (1 : Mat I)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast he)
  have hC₁ : C₁.PosDef := hId.posSemidef_add hB₁
  have hC₂ : C₂.PosDef := hId.posSemidef_add hB₂
  have heq : (B₁ + B₂) + ((e + e : ℝ) : ℂ) • 1 = C₁ + C₂ := by
    dsimp only [C₁, C₂]
    rw [Complex.ofReal_add, add_smul]
    abel
  change div f (A₁ + A₂) ((B₁ + B₂) + ((e + e : ℝ) : ℂ) • 1) ≤ div f A₁ C₁ + div f A₂ C₂
  rw [heq]
  simp only [div, if_pos (supports_of_pd _ (hC₁.add hC₂)), if_pos (supports_of_pd _ hC₁),
    if_pos (supports_of_pd _ hC₂), ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact quasi_add f hconv hA₁ hA₂ hC₁ hC₂

private theorem div_scale [Nonempty I] (f : ℝ → ℝ) (hf : DivergenceGenerator f)
    {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) (p : ℝ) (hp : 0 ≤ p) :
    div f ((p : ℂ) • A) ((p : ℂ) • B) = (p : EReal) * div f A B :=
  (corollary_2_5 (J := I) f hf A B A B A B hA hB hA hB hA hB).1 p hp

private theorem div_sum_le [Nonempty I] {κ : Type} (s : Finset κ) (A B : κ → Mat I)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (f : ℝ → ℝ) (hf : DivergenceGenerator f) (hconv : SemidefiniteOperatorConvex f) :
    div f (∑ i ∈ s, A i) (∑ i ∈ s, B i) ≤ ∑ i ∈ s, div f (A i) (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := div_scale f hf (A := (0 : Mat I)) (B := (0 : Mat I)) PosSemidef.zero PosSemidef.zero 0 le_rfl
    simpa using h0.le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (div_add f hf hconv (hA i) (posSemidef_sum s fun j _ => hA j)
      (hB i) (posSemidef_sum s fun j _ => hB j)).trans (add_le_add_right ih _)

end FDivConvexity

open FDivConvexity

theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {r : ℕ}
    (X Y : Fin r → Mat I) (hX : ∀ i, (X i).PosSemidef) (hY : ∀ i, (Y i).PosSemidef)
    (p : Fin r → ℝ) (hp : ∀ i, 0 ≤ p i) (f : ℝ → ℝ)
    (hf : DivergenceGenerator f) (hconv : SemidefiniteOperatorConvex f) :
    div f (∑ i, (p i : ℂ) • X i) (∑ i, (p i : ℂ) • Y i) ≤
      ∑ i, (p i : EReal) * div f (X i) (Y i) := by
  simpa only [div_scale f hf (hX _) (hY _) _ (hp _)] using
    div_sum_le Finset.univ (fun i => (p i : ℂ) • X i) (fun i => (p i : ℂ) • Y i)
      (fun i => (hX i).smul (α := ℝ) (hp i)) (fun i => (hY i).smul (α := ℝ) (hp i)) f hf hconv
