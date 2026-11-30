-- Prove2me | solution 1 for MuirheadMST.wishart_schur_complement
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T18:13:16.0643+00:00
-- url     : https://prove2.me/submissions/aa057613-a512-444e-911d-d9d1b622d6e8

import Mathlib
import Definitions.hex_de.hex_8e.Def_MuirheadMST_Wishart
import Definitions.hex_77.hex_91.Def_MuirheadMST_WishartBlocks
import Theorems.hex_aa.hex_d3.Thm_MathlibGap_multivariateGaussian_map_prod_toEuclideanLin
import Theorems.hex_d6.hex_8a.Thm_MathlibGap_multivariateGaussian_map_toEuclideanLin
import Theorems.hex_7b.hex_3b.Thm_MathlibGap_multivariateGaussian_submodule_null
import Theorems.hex_e1.hex_73.Thm_MathlibGap_ae_linearIndependent_castLE
import Theorems.hex_22.hex_d9.Thm_MathlibGap_measurable_inv_arr
import Theorems.hex_7e.hex_b2.Thm_MathlibGap_map_prod_eq_prod_of_ae_fibre

-- vendored from Solutions.Lib.MuirheadBlockSplit
section Solutions_Lib_MuirheadBlockSplit

open MeasureTheory ProbabilityTheory WithLp
open scoped Matrix

namespace MuirheadMST

/-- The regression residual `x₁ - S₁₂ S₂₂⁻¹ x₂` of a partitioned vector `x = (x₁, x₂)`. -/
noncomputable def rowRes {k l : ℕ} (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ)
    (x : EuclideanSpace ℝ (Fin (k + l))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a => x.ofLp (Fin.castAdd l a) -
    ∑ b, (block12 S * (block22 S)⁻¹) a b * x.ofLp (Fin.natAdd k b)

/-- The lower block `x₂` of a partitioned vector `x = (x₁, x₂)`. -/
def rowLow {k l : ℕ} (x : EuclideanSpace ℝ (Fin (k + l))) : EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 fun b => x.ofLp (Fin.natAdd k b)

namespace BlockSplit

variable {k l : ℕ}

/-- Selection of the top coordinates, `Pk x = x₁`. -/
abbrev Pk (k l : ℕ) : Matrix (Fin k) (Fin (k + l)) ℝ :=
  (1 : Matrix (Fin (k + l)) (Fin (k + l)) ℝ).submatrix (Fin.castAdd l) (Equiv.refl _)

/-- Selection of the bottom coordinates, `Pl x = x₂`. -/
abbrev Pl (k l : ℕ) : Matrix (Fin l) (Fin (k + l)) ℝ :=
  (1 : Matrix (Fin (k + l)) (Fin (k + l)) ℝ).submatrix (Fin.natAdd k) (Equiv.refl _)

/-- The matrix of `rowRes S`: `[I | -S₁₂ S₂₂⁻¹]`. -/
noncomputable abbrev A1 (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) : Matrix (Fin k) (Fin (k + l)) ℝ :=
  Pk k l - (block12 S * (block22 S)⁻¹) * Pl k l

lemma rowRes_eq (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (x : EuclideanSpace ℝ (Fin (k + l))) :
    rowRes S x = Matrix.toEuclideanLin (A1 S) x := by
  have hPk : ∀ v : Fin (k + l) → ℝ, Pk k l *ᵥ v = fun a => v (Fin.castAdd l a) := by
    intro v; rw [Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]; rfl
  have hPl : ∀ v : Fin (k + l) → ℝ, Pl k l *ᵥ v = fun b => v (Fin.natAdd k b) := by
    intro v; rw [Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]; rfl
  ext a
  simp only [rowRes, A1, Matrix.toLpLin_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    hPk, hPl]
  simp [Matrix.mulVec, dotProduct]

lemma rowLow_eq (x : EuclideanSpace ℝ (Fin (k + l))) :
    rowLow x = Matrix.toEuclideanLin (Pl k l) x := by
  ext b
  simp [rowLow]

lemma A1_mul (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) :
    A1 S * S = S.submatrix (Fin.castAdd l) id -
      (block12 S * (block22 S)⁻¹) * S.submatrix (Fin.natAdd k) id := by
  simp [A1, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_submatrix_mul]

lemma cross_eq_zero (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hS : S.PosDef) :
    A1 S * S * (Pl k l)ᵀ = 0 := by
  have hD : IsUnit (block22 S).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hS.submatrix (Fin.natAdd_injective l k)).isUnit
  rw [A1_mul, Matrix.transpose_submatrix, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_submatrix_one, Matrix.mul_submatrix_one]
  change block12 S - block12 S * (block22 S)⁻¹ * block22 S = 0
  exact sub_eq_zero.2 (Matrix.nonsing_inv_mul_cancel_right _ _ hD).symm

lemma res_cov (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hS : S.PosDef) :
    A1 S * S * (A1 S)ᵀ = schur11 S := by
  have h0 := cross_eq_zero S hS
  rw [A1, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ← A1,
    h0, Matrix.zero_mul, sub_zero, A1_mul, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_submatrix_one, Matrix.mul_submatrix_one]
  rfl

lemma low_cov (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) :
    Pl k l * S * (Pl k l)ᵀ = block22 S := by
  rw [Matrix.one_submatrix_mul, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.mul_submatrix_one]
  rfl

end BlockSplit

end MuirheadMST



namespace MuirheadMST.BlockSplit

variable {k l : ℕ}

/-- One row: the residual and the lower block of `x ~ N(0, S)` are independent, with laws
`N(0, S₁₁·₂)` and `N(0, S₂₂)`. -/
theorem row_split (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hS : S.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (k + l))) S).map
        (fun x => (rowRes S x, rowLow x)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (schur11 S)).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) (block22 S)) := by
  simp_rw [rowRes_eq, rowLow_eq]
  rw [MathlibGap.multivariateGaussian_map_prod_toEuclideanLin S hS.posSemidef _ _
    (cross_eq_zero S hS), res_cov S hS, low_cov S]

end MuirheadMST.BlockSplit

open MuirheadMST

theorem block_split (k l n : ℕ) (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hS : S.PosDef) :
    (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin (k + l))) S).map
        (fun Z => (fun i => rowRes S (Z i), fun i => rowLow (Z i))) =
      (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (schur11 S)).prod
        (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) (block22 S)) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (k + l)) => (rowRes S x, rowLow x)) := by
    simp_rw [BlockSplit.rowRes_eq, BlockSplit.rowLow_eq]
    exact (LinearMap.continuous_of_finiteDimensional _).measurable.prodMk
      (LinearMap.continuous_of_finiteDimensional _).measurable
  have hg : Measurable fun (Z : Fin n → EuclideanSpace ℝ (Fin (k + l))) i =>
      (rowRes S (Z i), rowLow (Z i)) :=
    measurable_pi_lambda _ fun i => hmeas.comp (measurable_pi_apply i)
  calc _ = ((Measure.pi fun _ : Fin n => multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin (k + l))) S).map
          fun Z i => (rowRes S (Z i), rowLow (Z i))).map
        (MeasurableEquiv.arrowProdEquivProdArrow _ _ _) :=
        (Measure.map_map (MeasurableEquiv.measurable _) hg).symm
    _ = (Measure.pi fun _ : Fin n =>
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (schur11 S)).prod
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) (block22 S))).map
        (MeasurableEquiv.arrowProdEquivProdArrow _ _ _) := by
      rw [Measure.pi_map_pi (fun _ => hmeas.aemeasurable), BlockSplit.row_split S hS]
    _ = _ := (measurePreserving_arrowProdEquivProdArrow _ _ _ _ _).map_eq

end Solutions_Lib_MuirheadBlockSplit

-- vendored from Solutions.Lib.MuirheadFixedZ2
section Solutions_Lib_MuirheadFixedZ2

/-!
Definitions for the fixed-`Z₂` step of Muirhead's Theorem 3.2.10. Rows `E i ∈ ℝᵏ` and `Z i ∈ ℝˡ`
of two data matrices with the same `n` rows.
-/


namespace MuirheadMST

/-- The cross-product matrix `EᵀZ`: entry `(a, b)` is `∑_i E_{ia} Z_{ib}`. -/
def crossProd {n k l : ℕ} (E : Fin n → EuclideanSpace ℝ (Fin k)) (Z : Fin n → EuclideanSpace ℝ (Fin l)) :
    Fin k → Fin l → ℝ :=
  fun a b => ∑ i, (E i).ofLp a * (Z i).ofLp b

/-- The Schur complement `EᵀE - EᵀZ (ZᵀZ)⁻¹ ZᵀE`, with Mathlib's `⁻¹` (`0` for a singular `ZᵀZ`). -/
noncomputable def gramSchur {n k l : ℕ} (E : Fin n → EuclideanSpace ℝ (Fin k)) (Z : Fin n → EuclideanSpace ℝ (Fin l)) :
    Fin k → Fin k → ℝ :=
  fun a b => gram E a b - ∑ c, ∑ d, crossProd E Z a c * (Matrix.of (gram Z))⁻¹ c d * crossProd E Z b d

end MuirheadMST


/-! Muirhead Theorem 3.2.10, fixed-`Z` step. For a fixed `n × l` matrix `Z` with `ZᵀZ` invertible and
i.i.d. `N_k(0, T)` rows `E i`, the Schur complement `EᵀE - EᵀZ(ZᵀZ)⁻¹ZᵀE` has law `W_k(n - l, T)` and is
independent of `EᵀZ`. Choose an orthogonal `R` whose last `n - l` columns are orthogonal to the columns
of `Z`, and write `E = R Y` (`mix R Y`); then `Y` again has i.i.d. `N_k(0, T)` rows, `EᵀZ = Y₁ᵀ W₁` and the
Schur complement is `Y₂ᵀ Y₂`, where `Y₁, Y₂` are the first `l` and last `n - l` rows of `Y` and
`W₁` is the (invertible) top block of `RᵀZ`. -/

open MeasureTheory ProbabilityTheory WithLp
open scoped Matrix MatrixOrder


namespace FixedZ2

open MuirheadMST

-- Row mixing by an orthogonal matrix, copied from `Solutions/Lib/Kan.lean` (`KanK1`).
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Mixing the rows of a sample by a matrix `H`: row `s` of the result is `∑ t, H s t • z t`. -/
def mix {h N : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) (z : Fin h → E N) : Fin h → E N :=
  fun s => ∑ t, H s t • z t

lemma measurable_mix {h N : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) : Measurable (mix (N := N) H) := by
  unfold mix; fun_prop

/-- Transposing an array of i.i.d. `N(0,1)` entries preserves its law. -/
lemma transpose_mp (m n : ℕ) :
    MeasurePreserving (fun (x : Fin n → Fin m → ℝ) j i => x i j)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) := by
  have hm : Measurable (fun (x : Fin n → Fin m → ℝ) j i => x i j) := by fun_prop
  refine ⟨hm, (Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => (gaussianReal 0 1).toFiniteSpanningSetsIn)
    fun s hs => ?_).symm⟩
  choose u hu hus using hs
  have hs' : s = fun j => Set.pi Set.univ (u j) := funext fun j => (hus j).symm
  subst hs'
  have hu' : ∀ j i, MeasurableSet (u j i) := fun j i => hu j i (Set.mem_univ _)
  have hpre : (fun (x : Fin n → Fin m → ℝ) j i => x i j) ⁻¹'
      Set.pi Set.univ (fun j => Set.pi Set.univ (u j)) =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => u j i)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_comm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi fun j => MeasurableSet.univ_pi (hu' j)), hpre,
    Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact Finset.prod_comm

/-- An orthogonal matrix as a linear isometry of `ℝʰ`. -/
noncomputable def rot {h : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) (hH : Hᵀ * H = 1) : E h ≃ₗᵢ[ℝ] E h :=
  ((Matrix.toEuclideanLin H).isometryOfInner fun x y => by
    simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hH,
      Matrix.vecMul_one]).toLinearIsometryEquiv rfl

/-- Mixing i.i.d. standard Gaussian rows by an orthogonal matrix preserves their law: in column
form, the mixing is the rotation `H` applied to each (standard Gaussian) column. -/
lemma mix_std {h N : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) (hH : Hᵀ * H = 1) :
    MeasurePreserving (mix H) (Measure.pi fun _ : Fin h => stdGaussian (E N))
      (Measure.pi fun _ => stdGaussian (E N)) := by
  have hA : ∀ k l : ℕ, MeasurePreserving (fun (x : Fin k → Fin l → ℝ) i => toLp 2 (x i))
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => stdGaussian (E l)) := fun k l =>
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  -- transposition between `h` rows in `ℝᴺ` and `N` columns in `ℝʰ`, both ways
  have htr : ∀ k l : ℕ, MeasurePreserving (fun (z : Fin k → E l) j => toLp 2 (fun t => z t j))
      (Measure.pi fun _ => stdGaussian (E l)) (Measure.pi fun _ => stdGaussian (E k)) := by
    intro k l
    refine ⟨by fun_prop, ?_⟩
    rw [← (hA k l).map_eq, Measure.map_map (by fun_prop) (hA k l).measurable]
    exact ((hA l k).comp (transpose_mp l k)).map_eq
  have hρ : MeasurePreserving (fun (w : Fin N → E h) j => rot H hH (w j))
      (Measure.pi fun _ => stdGaussian (E h)) (Measure.pi fun _ => stdGaussian (E h)) :=
    measurePreserving_pi _ _ fun _ => ⟨(rot H hH).continuous.measurable, stdGaussian_map _⟩
  have hc := ((htr N h).comp hρ).comp (htr h N)
  convert hc using 1
  funext z s
  ext j
  simp [mix, rot, Matrix.mulVec, dotProduct]

/-- Same for i.i.d. `N(0, Σ)` rows: they are `√Σ` applied to standard ones, which commutes with mixing. -/
lemma mix_gauss {h N : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) (hH : Hᵀ * H = 1)
    (S : Matrix (Fin N) (Fin N) ℝ) :
    MeasurePreserving (mix H) (Measure.pi fun _ : Fin h => multivariateGaussian 0 S)
      (Measure.pi fun _ => multivariateGaussian 0 S) := by
  set R : E N →L[ℝ] E N := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hR : multivariateGaussian (0 : E N) S = (stdGaussian (E N)).map R := by
    simp [multivariateGaussian, R]
  let Rr : (Fin h → E N) → (Fin h → E N) := fun z t => R (z t)
  have hpi : Measure.pi (fun _ : Fin h => multivariateGaussian 0 S) =
      (Measure.pi fun _ => stdGaussian (E N)).map Rr := by
    rw [hR, Measure.pi_map_pi (f := fun _ => ⇑R) (fun _ => by fun_prop)]
  have hcomm : mix H ∘ Rr = Rr ∘ mix H := by
    funext z s
    simp [mix, Rr, map_sum, map_smul]
  refine ⟨measurable_mix H, ?_⟩
  rw [hpi, Measure.map_map (measurable_mix H) (by fun_prop), hcomm,
    ← Measure.map_map (by fun_prop) (measurable_mix H), (mix_std H hH).map_eq]

/-- A list of rows as a matrix. -/
def mat {n k : ℕ} (y : Fin n → E k) : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i a => (y i).ofLp a

lemma crossProd_eq {n k l : ℕ} (y : Fin n → E k) (w : Fin n → E l) :
    Matrix.of (crossProd y w) = (mat y)ᵀ * mat w := by
  ext a b
  simp [crossProd, mat, Matrix.mul_apply]

lemma mat_mix {h k : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) (y : Fin h → E k) :
    mat (mix H y) = H * mat y := by
  ext i a
  simp [mat, mix, Matrix.mul_apply]

/-- Mixing both factors by the same orthogonal matrix leaves the cross product unchanged. -/
lemma crossProd_mix {h k l : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) (hH : Hᵀ * H = 1)
    (y : Fin h → E k) (w : Fin h → E l) : crossProd (mix H y) (mix H w) = crossProd y w := by
  have h := crossProd_eq (mix H y) (mix H w)
  rw [mat_mix, mat_mix, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ, hH,
    Matrix.one_mul, ← crossProd_eq] at h
  exact Matrix.of.injective h

lemma gramSchur_mix {h k l : ℕ} (H : Matrix (Fin h) (Fin h) ℝ) (hH : Hᵀ * H = 1)
    (y : Fin h → E k) (w : Fin h → E l) : gramSchur (mix H y) (mix H w) = gramSchur y w := by
  have hg : ∀ {p : ℕ} (v : Fin h → E p), gram (mix H v) = gram v := fun v => crossProd_mix H hH v v
  funext a b
  simp only [gramSchur, hg, crossProd_mix H hH]

/-- `R Rᵀ = 1`, so mixing by `Rᵀ` and then by `R` is the identity. -/
lemma mix_mix_transpose {h l : ℕ} (R : Matrix (Fin h) (Fin h) ℝ) (hR : Rᵀ * R = 1) (w : Fin h → E l) :
    mix R (mix Rᵀ w) = w := by
  have hRR : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have h := mat_mix R (mix Rᵀ w)
  rw [mat_mix Rᵀ, ← Matrix.mul_assoc, hRR, Matrix.one_mul] at h
  funext i
  ext a
  exact congrFun (congrFun h i) a

/-- Splitting `l + m` rows into the first `l` and the last `m`. -/
def split {l m k : ℕ} (y : Fin (l + m) → E k) : (Fin l → E k) × (Fin m → E k) :=
  (fun t => y (Fin.castAdd m t), fun s => y (Fin.natAdd l s))

/-- The two blocks of i.i.d. rows are independent: `split` carries the product law to a product. -/
lemma split_mp {l m k : ℕ} (μ : Measure (E k)) [SigmaFinite μ] :
    MeasurePreserving (split (l := l) (m := m))
      (Measure.pi fun _ => μ) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (l + m) => μ) finSumFinEquiv).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin l ⊕ Fin m => μ)
  convert h2.comp h1 using 1
  funext y
  simp only [split, MeasurableEquiv.sumPiEquivProdPi, Function.comp_apply]
  exact Prod.ext rfl rfl

/-- `YᵀW = Y₁ᵀW₁ + Y₂ᵀW₂` for the row blocks. -/
lemma crossProd_split {l m k p : ℕ} (y : Fin (l + m) → E k) (w : Fin (l + m) → E p) :
    crossProd y w = crossProd (split y).1 (split w).1 + crossProd (split y).2 (split w).2 := by
  funext a b
  simp [crossProd, split, Fin.sum_univ_add]

/-- An orthogonal `R` whose last `m` columns are orthogonal to the `l` columns of `Z`. -/
lemma exists_rot {l m : ℕ} (Z : Fin (l + m) → E l) :
    ∃ R : Matrix (Fin (l + m)) (Fin (l + m)) ℝ, Rᵀ * R = 1 ∧ (split (mix Rᵀ Z)).2 = 0 := by
  let z : Fin l → E (l + m) := fun c => toLp 2 fun i => (Z i).ofLp c
  let K : Submodule ℝ (E (l + m)) := Submodule.span ℝ (Set.range z)
  have hK : Module.finrank ℝ K ≤ l := by
    have h := finrank_range_le_card (R := ℝ) z
    rw [Fintype.card_fin] at h
    exact h
  have hKo : m ≤ Module.finrank ℝ Kᗮ := by
    have := K.finrank_add_finrank_orthogonal
    simp only [finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  let ob := stdOrthonormalBasis ℝ Kᗮ
  let u : Fin m → E (l + m) := fun s => (ob (Fin.castLE hKo s) : E (l + m))
  let v : Fin (l + m) → E (l + m) := Fin.append (fun _ : Fin l => 0) u
  have hv : Orthonormal ℝ ((Set.range (Fin.natAdd l)).domRestrict v) := by
    have ho := ob.orthonormal
    rw [orthonormal_iff_ite] at ho ⊢
    rintro ⟨_, s, rfl⟩ ⟨_, s', rfl⟩
    show inner ℝ (v (Fin.natAdd l s)) (v (Fin.natAdd l s')) = _
    simp only [v, Fin.append_right, u]
    rw [← Submodule.coe_inner, ho]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext (Fin.ext (by simpa [Fin.ext_iff] using h1))) h2
    · have h3 := congrArg (fun x : Set.range (Fin.natAdd l) => (x : Fin (l + m)).val) h2
      exact absurd (Fin.ext (by simpa using h3)) h1
    · rfl
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun i s => b s i, ?_, ?_⟩
  · ext s s'
    have ho := b.orthonormal
    rw [orthonormal_iff_ite] at ho
    rw [Matrix.mul_apply, Matrix.one_apply, ← ho s s']
    simp [PiLp.inner_apply, mul_comm]
  · funext s
    ext c
    have hbs : b (Fin.natAdd l s) = u s := by
      rw [hb _ ⟨s, rfl⟩]
      simp [v]
    have hin : u s ∈ Kᗮ := (ob _).2
    have hzc : z c ∈ K := Submodule.subset_span ⟨c, rfl⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal hzc hin
    rw [← hbs] at h0
    simpa [split, mix, z, PiLp.inner_apply, mul_comm] using h0

lemma schur_sum {n k l : ℕ} (y : Fin n → E k) (w : Fin n → E l) (a b : Fin k) :
    ∑ c, ∑ d, crossProd y w a c * (Matrix.of (gram w))⁻¹ c d * crossProd y w b d =
      (Matrix.of (crossProd y w) * (Matrix.of (gram w))⁻¹ * (Matrix.of (crossProd y w))ᵀ) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- With `W` square and `WᵀW` invertible, `YᵀW (WᵀW)⁻¹ WᵀY = YᵀY`. -/
lemma schur_square {l k : ℕ} (y : Fin l → E k) (w : Fin l → E l) (hw : (Matrix.of (gram w)).det ≠ 0) :
    gramSchur y w = 0 := by
  have hg : Matrix.of (gram w) = (mat w)ᵀ * mat w := crossProd_eq w w
  have hW : IsUnit (mat w).det := by
    rw [hg, Matrix.det_mul, Matrix.det_transpose] at hw
    exact isUnit_iff_ne_zero.mpr fun h => hw (by simp [h])
  have hWt : IsUnit (mat w)ᵀ.det := by rwa [Matrix.det_transpose]
  have key : Matrix.of (crossProd y w) * (Matrix.of (gram w))⁻¹ * (Matrix.of (crossProd y w))ᵀ =
      (mat y)ᵀ * mat y := by
    rw [hg, crossProd_eq, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (mat y)ᵀ * mat w * ((mat w)⁻¹ * (mat w)ᵀ⁻¹) * ((mat w)ᵀ * mat y)
        = (mat y)ᵀ * (mat w * (mat w)⁻¹) * ((mat w)ᵀ⁻¹ * (mat w)ᵀ) * mat y := by
          simp only [Matrix.mul_assoc]
      _ = (mat y)ᵀ * mat y := by
          rw [Matrix.mul_nonsing_inv _ hW, Matrix.nonsing_inv_mul _ hWt, Matrix.mul_one, Matrix.mul_one]
  funext a b
  have hgy := congrFun (congrFun (crossProd_eq y y) a) b
  simp only [Matrix.of_apply] at hgy
  simp only [gramSchur, schur_sum, key, Pi.zero_apply]
  rw [show gram y a b = crossProd y y a b from rfl, hgy, sub_self]

/-- The algebraic core: after the rotation, the pair is `(Y₂ᵀY₂, Y₁ᵀW₁)`. -/
lemma pair_eq {l m k : ℕ} (R : Matrix (Fin (l + m)) (Fin (l + m)) ℝ) (hR : Rᵀ * R = 1)
    (Z : Fin (l + m) → E l) (hZ : (Matrix.of (gram Z)).det ≠ 0) (h2 : (split (mix Rᵀ Z)).2 = 0)
    (y : Fin (l + m) → E k) :
    (gramSchur (mix R y) Z, crossProd (mix R y) Z) =
      (gram (split y).2, crossProd (split y).1 (split (mix Rᵀ Z)).1) := by
  set w := mix Rᵀ Z with hw
  have hZw : Z = mix R w := (mix_mix_transpose R hR Z).symm
  have hcw : ∀ {p : ℕ} (v : Fin (l + m) → E p), crossProd v w = crossProd (split v).1 (split w).1 := by
    intro p v
    rw [crossProd_split, h2]
    funext a b
    simp [crossProd]
  have hgw : gram w = gram (split w).1 := hcw w
  have hgy : gram y = gram (split y).1 + gram (split y).2 := crossProd_split y y
  have hgmix : gram (mix R w) = gram w := crossProd_mix R hR w w
  have hZ' : (Matrix.of (gram (split w).1)).det ≠ 0 := by
    rw [← hgw, ← hgmix, ← hZw]
    exact hZ
  have hsq := schur_square (split y).1 (split w).1 hZ'
  rw [hZw, gramSchur_mix R hR, crossProd_mix R hR, hcw]
  refine Prod.ext ?_ rfl
  funext a b
  have h := congrFun (congrFun hsq a) b
  simp only [gramSchur, Pi.zero_apply] at h
  simp only [gramSchur, hcw, hgw, hgy, Pi.add_apply]
  linarith

end FixedZ2

open FixedZ2 in
theorem fixed_Z2_indep (k l n : ℕ) (hln : l ≤ n) (T : Matrix (Fin k) (Fin k) ℝ) (hT : T.PosDef)
    (Z : Fin n → EuclideanSpace ℝ (Fin l)) (hZ : (Matrix.of (MuirheadMST.gram Z)).det ≠ 0) :
    (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) T).map
        (fun E => (MuirheadMST.gramSchur E Z, MuirheadMST.crossProd E Z)) =
      (MuirheadMST.wishart k (n - l) T).prod
        ((Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) T).map
          (fun E => MuirheadMST.crossProd E Z)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hln
  rw [Nat.add_sub_cancel_left]
  obtain ⟨R, hR, h2⟩ := exists_rot Z
  set μ := multivariateGaussian (0 : E k) T
  set w1 := (split (mix Rᵀ Z)).1
  have hsp := split_mp (l := l) (m := m) μ
  have hg : Measurable (MuirheadMST.gram (n := m) (m := k)) := by unfold MuirheadMST.gram; fun_prop
  have hc : Measurable (fun y : Fin l → E k => MuirheadMST.crossProd y w1) := by
    unfold MuirheadMST.crossProd; fun_prop
  have hF : Measurable (fun x : Fin (l + m) → E k => (MuirheadMST.gramSchur x Z, MuirheadMST.crossProd x Z)) := by
    unfold MuirheadMST.gramSchur MuirheadMST.gram MuirheadMST.crossProd; fun_prop
  have hC : Measurable (fun x : Fin (l + m) → E k => MuirheadMST.crossProd x Z) := by
    unfold MuirheadMST.crossProd; fun_prop
  have hlhs : (fun x : Fin (l + m) → E k => (MuirheadMST.gramSchur x Z, MuirheadMST.crossProd x Z)) ∘ mix R =
      (Prod.swap ∘ Prod.map (fun y => MuirheadMST.crossProd y w1) MuirheadMST.gram) ∘ split := by
    funext y
    exact pair_eq R hR Z hZ h2 y
  have hrhs : (fun x : Fin (l + m) → E k => MuirheadMST.crossProd x Z) ∘ mix R =
      ((fun y => MuirheadMST.crossProd y w1) ∘ Prod.fst) ∘ split := by
    funext y
    exact congrArg Prod.snd (pair_eq R hR Z hZ h2 y)
  rw [← (mix_gauss R hR T).map_eq, Measure.map_map hF (measurable_mix R),
    Measure.map_map hC (measurable_mix R), hlhs, hrhs, ← Measure.map_map (by fun_prop) hsp.measurable,
    ← Measure.map_map (by fun_prop) hsp.measurable, hsp.map_eq, ← Measure.map_map hc measurable_fst,
    Measure.map_fst_prod, ← Measure.map_map measurable_swap (hc.prodMap hg), ← Measure.map_prod_map _ _ hc hg,
    Measure.prod_swap]
  simp [MuirheadMST.wishart, MuirheadMST.normalDataMatrix, μ]

end Solutions_Lib_MuirheadFixedZ2

-- vendored from Solutions.Lib.MuirheadGram
section Solutions_Lib_MuirheadGram

open MeasureTheory ProbabilityTheory
open MuirheadMST

namespace P2mLib.MuirheadGram


/-- If the first `l` rows of `Z` are linearly independent, then `Z'Z` is invertible:
`a'Z'Za = ‖Za‖² = 0` forces `a` orthogonal to every row, hence to all of `ℝ^l`. -/
lemma gram_det_ne_zero_of_linearIndependent {n l : ℕ} (hn : l ≤ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin l))
    (h : LinearIndependent ℝ (fun j : Fin l => Z (Fin.castLE hn j))) :
    (Matrix.of (gram Z)).det ≠ 0 := by
  intro hdet
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let M : Matrix (Fin n) (Fin l) ℝ := Matrix.of fun i j => (Z i).ofLp j
  have hG : Matrix.of (gram Z) = M.transpose * M := by
    ext j k; simp [M, gram, Matrix.mul_apply]
  have hMa : M.mulVec a = 0 := by
    have h0 : a ⬝ᵥ (M.transpose * M).mulVec a = 0 := by rw [← hG, ha, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
    exact dotProduct_self_eq_zero.mp h0
  set b : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 a
  have horth : ∀ i, inner ℝ b (Z i) = 0 := fun i => by
    simpa [b, M, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using congrFun hMa i
  have htop := h.span_eq_top_of_card_eq_finrank' (by simp)
  have hle : Submodule.span ℝ (Set.range fun j : Fin l => Z (Fin.castLE hn j)) ≤ (ℝ ∙ b)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr (horth _)
  rw [htop] at hle
  have hb : b ∈ (ℝ ∙ b)ᗮ := hle Submodule.mem_top
  have : b = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal_singleton_iff_inner_right).mp hb)
  exact ha0 (by simpa [b] using this)

theorem gram_det_ae_ne_zero (l n : ℕ) (hn : l ≤ n) (T : Matrix (Fin l) (Fin l) ℝ) (hT : T.PosDef) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T),
      (Matrix.of (gram Z)).det ≠ 0 := by
  filter_upwards [MathlibGap.ae_linearIndependent_castLE _ (MathlibGap.multivariateGaussian_submodule_null T hT) n l hn
    (by simp)] with Z hZ
  exact gram_det_ne_zero_of_linearIndependent hn Z hZ

end P2mLib.MuirheadGram

end Solutions_Lib_MuirheadGram

-- vendored from Solutions.Lib.MuirheadBlockInv
section Solutions_Lib_MuirheadBlockInv

open MuirheadMST Matrix

theorem block11_inv_inv (k l : ℕ) (B : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hB : B.PosDef) :
    (block11 B⁻¹)⁻¹ = schur11 B := by
  set e : Fin k ⊕ Fin l ≃ Fin (k + l) := finSumFinEquiv
  have hblocks : ∀ M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ,
      M.submatrix e e = fromBlocks (block11 M) (block12 M) (block21 M) (block22 M) := by
    intro M
    ext (i | i) (j | j) <;> simp [e, block11, block12, block21, block22]
  have hD : (block22 B).PosDef := hB.submatrix (fun a b h => by simpa using h)
  let : Invertible (block22 B) := hD.isUnit.invertible
  let : Invertible (fromBlocks (block11 B) (block12 B) (block21 B) (block22 B)) :=
    (hblocks B ▸ (hB.submatrix e.injective).isUnit).invertible
  have hS : schur11 B = block11 B - block12 B * ⅟(block22 B) * block21 B := by
    simp [schur11, invOf_eq_nonsing_inv]
  let := invertibleOfFromBlocks₂₂Invertible (block11 B) (block12 B) (block21 B) (block22 B)
  have h := invOf_fromBlocks₂₂_eq (block11 B) (block12 B) (block21 B) (block22 B)
  rw [invOf_eq_nonsing_inv, ← hblocks, inv_submatrix_equiv, hblocks] at h
  have h11 := congrArg toBlocks₁₁ h
  simp only [toBlocks_fromBlocks₁₁] at h11
  rw [h11, invOf_eq_nonsing_inv, inv_inv_of_invertible, hS]

end Solutions_Lib_MuirheadBlockInv

-- vendored from Solutions.Lib.MuirheadMeasurable
section Solutions_Lib_MuirheadMeasurable

open MeasureTheory ProbabilityTheory
open MuirheadMST

namespace SchurAssembly

/-- The Schur complement, as a map on `(k + l) × (k + l)` arrays. -/
lemma measurable_schur11_arr (k l : ℕ) :
    Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ => Matrix.of.symm (schur11 (Matrix.of B))) := by
  have hX : Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ =>
      fun i j : Fin l => B (Fin.natAdd k i) (Fin.natAdd k j)) := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _))
  have hInv := (MathlibGap.measurable_inv_arr l).comp hX
  have hc : ∀ (a b : Fin (k + l)), Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ => B a b) :=
    fun a b => (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hi : ∀ (c d : Fin l), Measurable (fun B : Fin (k + l) → Fin (k + l) → ℝ =>
      Matrix.of.symm ((Matrix.of (fun i j => B (Fin.natAdd k i) (Fin.natAdd k j)))⁻¹) d c) :=
    fun c d => (measurable_pi_apply c).comp ((measurable_pi_apply d).comp hInv)
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [schur11, block11, block12, block21, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.of_symm_apply, Matrix.of_apply]
  refine Measurable.sub (hc _ _) (Finset.measurable_sum _ fun c _ => ?_)
  refine Measurable.mul (Finset.measurable_sum _ fun d _ => ?_) (hc _ _)
  exact (hc _ _).mul (hi _ _)

/-- The pair of off-diagonal and bottom-right blocks, as a map on `(k + l) × (k + l)` arrays. -/
lemma measurable_block_pair {k l : ℕ} :
    Measurable (fun A : Fin (k + l) → Fin (k + l) → ℝ =>
      (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A)))) := by
  have hc : ∀ (a b : Fin (k + l)), Measurable (fun A : Fin (k + l) → Fin (k + l) → ℝ => A a b) :=
    fun a b => (measurable_pi_apply b).comp (measurable_pi_apply a)
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    simp only [block12, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_symm_apply]
    exact hc _ _
  · refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    simp only [block22, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_symm_apply]
    exact hc _ _

end SchurAssembly

end Solutions_Lib_MuirheadMeasurable

-- vendored from Solutions.Lib.MuirheadShift
section Solutions_Lib_MuirheadShift

open scoped Matrix

namespace MuirheadMST

/-- The vector `(e + B w, w) ∈ ℝ^(k+l)`: `e + B w` in the first `k` coordinates, `w` in the last `l`.
Rows `shiftRow B (E i) (Z2 i)` are the regression model `Z₁ = E + Z₂ Bᵀ` stacked over `Z₂`. -/
def shiftRow {k l : ℕ} (B : Matrix (Fin k) (Fin l) ℝ) (e : EuclideanSpace ℝ (Fin k))
    (w : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin (k + l)) :=
  WithLp.toLp 2 fun a => Fin.addCases (fun i => e.ofLp i + ∑ b, B i b * w.ofLp b) (fun j => w.ofLp j) a

section ShiftAlg

variable {k l n : ℕ} (B : Matrix (Fin k) (Fin l) ℝ) (E : Fin n → EuclideanSpace ℝ (Fin k))
    (Z2 : Fin n → EuclideanSpace ℝ (Fin l))

lemma shiftRow_castAdd (e : EuclideanSpace ℝ (Fin k)) (w : EuclideanSpace ℝ (Fin l)) (a : Fin k) :
    (shiftRow B e w).ofLp (Fin.castAdd l a) = e.ofLp a + ∑ b, B a b * w.ofLp b := by
  simp [shiftRow]

lemma shiftRow_natAdd (e : EuclideanSpace ℝ (Fin k)) (w : EuclideanSpace ℝ (Fin l)) (j : Fin l) :
    (shiftRow B e w).ofLp (Fin.natAdd k j) = w.ofLp j := by
  simp [shiftRow]

theorem block22_gram_shift :
    block22 (Matrix.of (gram fun i => shiftRow B (E i) (Z2 i))) = Matrix.of (gram Z2) := by
  ext a b
  simp [block22, gram, shiftRow_natAdd]

theorem block12_gram_shift :
    block12 (Matrix.of (gram fun i => shiftRow B (E i) (Z2 i))) =
      Matrix.of (crossProd E Z2) + B * Matrix.of (gram Z2) := by
  ext a b
  simp only [block12, gram, crossProd, Matrix.submatrix_apply, Matrix.of_apply, Matrix.add_apply,
    Matrix.mul_apply, shiftRow_castAdd, shiftRow_natAdd, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma block21_gram_shift :
    block21 (Matrix.of (gram fun i => shiftRow B (E i) (Z2 i))) =
      (Matrix.of (crossProd E Z2))ᵀ + Matrix.of (gram Z2) * Bᵀ := by
  have h := congrArg Matrix.transpose (block12_gram_shift B E Z2)
  rw [Matrix.transpose_add, Matrix.transpose_mul] at h
  have hV : (Matrix.of (gram Z2))ᵀ = Matrix.of (gram Z2) := by
    ext a b; simp [gram, mul_comm]
  rw [hV] at h
  rw [← h]
  ext a b
  simp [block12, block21, gram, mul_comm]

lemma block11_gram_shift :
    block11 (Matrix.of (gram fun i => shiftRow B (E i) (Z2 i))) =
      Matrix.of (gram E) + Matrix.of (crossProd E Z2) * Bᵀ + B * (Matrix.of (crossProd E Z2))ᵀ +
        B * Matrix.of (gram Z2) * Bᵀ := by
  ext a b
  simp only [block11, gram, crossProd, Matrix.submatrix_apply, Matrix.of_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, shiftRow_castAdd, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have h2 : ∑ j, ∑ i, (E i).ofLp a * (Z2 i).ofLp j * B b j =
      ∑ i, ∑ j, (E i).ofLp a * (B b j * (Z2 i).ofLp j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ c, ∑ i, B a c * ((E i).ofLp b * (Z2 i).ofLp c) =
      ∑ i, ∑ c, B a c * (Z2 i).ofLp c * (E i).ofLp b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ j, ∑ c, ∑ i, B a c * ((Z2 i).ofLp c * (Z2 i).ofLp j) * B b j =
      ∑ i, ∑ j, ∑ c, B a c * (Z2 i).ofLp c * (B b j * (Z2 i).ofLp j) := by
    calc _ = ∑ j, ∑ i, ∑ c, B a c * ((Z2 i).ofLp c * (Z2 i).ofLp j) * B b j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, h3, h4]
  ring

theorem schur11_gram_shift (hZ : (Matrix.of (gram Z2)).det ≠ 0) :
    schur11 (Matrix.of (gram fun i => shiftRow B (E i) (Z2 i))) = Matrix.of (gramSchur E Z2) := by
  have hV : IsUnit (Matrix.of (gram Z2)).det := isUnit_iff_ne_zero.mpr hZ
  have hS : Matrix.of (gramSchur E Z2) = Matrix.of (gram E) -
      Matrix.of (crossProd E Z2) * (Matrix.of (gram Z2))⁻¹ * (Matrix.of (crossProd E Z2))ᵀ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.sub_apply, gramSchur, FixedZ2.schur_sum]
  rw [schur11, block11_gram_shift, block12_gram_shift, block21_gram_shift, block22_gram_shift, hS]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ hV, Matrix.mul_nonsing_inv_cancel_left _ _ hV]
  abel

end ShiftAlg

theorem shiftRow_rowRes_rowLow {k l : ℕ} (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ)
    (x : EuclideanSpace ℝ (Fin (k + l))) :
    shiftRow (block12 S * (block22 S)⁻¹) (rowRes S x) (rowLow x) = x := by
  ext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp [shiftRow_castAdd, rowRes, rowLow]
  · simp [shiftRow_natAdd, rowLow]

end MuirheadMST

end Solutions_Lib_MuirheadShift

-- vendored from Solutions.Lib.MuirheadFubini
section Solutions_Lib_MuirheadFubini

open MeasureTheory ProbabilityTheory
open scoped Matrix


namespace MuirheadMST

/-- Entries of Mathlib's matrix inverse depend measurably on the entries. -/
lemma measurable_inv_entry {l : ℕ} (c d : Fin l) :
    Measurable fun M : Fin l → Fin l → ℝ => (Matrix.of M)⁻¹ c d := by
  have h : (fun M : Fin l → Fin l → ℝ => (Matrix.of M)⁻¹ c d) =
      fun M => ((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate c d := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [h]
  have hdet : Continuous fun M : Fin l → Fin l → ℝ => (Matrix.of M).det :=
    Continuous.matrix_det continuous_id
  have hadj : Continuous fun M : Fin l → Fin l → ℝ => (Matrix.of M).adjugate :=
    Continuous.matrix_adjugate continuous_id
  exact hdet.measurable.inv.mul
    ((continuous_apply d).comp ((continuous_apply c).comp hadj)).measurable

theorem fubini_schur (k l n : ℕ) (hln : l ≤ n) (T : Matrix (Fin k) (Fin k) ℝ) (hT : T.PosDef)
    (T2 : Matrix (Fin l) (Fin l) ℝ) (hT2 : T2.PosDef) :
    ((Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) T).prod
        (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T2)).map
      (fun p => (gramSchur p.1 p.2, (crossProd p.1 p.2, gram p.2))) =
    (wishart k (n - l) T).prod
      (((Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) T).prod
          (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) T2)).map
        (fun p => (crossProd p.1 p.2, gram p.2))) := by
  have hgram : ∀ {r m : ℕ}, Measurable (gram (n := r) (m := m)) := by
    intro r m; unfold gram; fun_prop
  have hc : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × (Fin n → EuclideanSpace ℝ (Fin l)) =>
      crossProd p.1 p.2 := by
    unfold crossProd; fun_prop
  have hS : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × (Fin n → EuclideanSpace ℝ (Fin l)) =>
      gramSchur p.1 p.2 := by
    have hi : ∀ c d, Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin k)) ×
        (Fin n → EuclideanSpace ℝ (Fin l)) => (Matrix.of (gram p.2))⁻¹ c d :=
      fun c d => (measurable_inv_entry c d).comp (hgram.comp measurable_snd)
    have hc' : ∀ a c, Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin k)) ×
        (Fin n → EuclideanSpace ℝ (Fin l)) => crossProd p.1 p.2 a c := fun a c => by
      unfold crossProd; fun_prop
    rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
    have hg' : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin k)) ×
        (Fin n → EuclideanSpace ℝ (Fin l)) => gram p.1 a b := by unfold gram; fun_prop
    exact hg'.sub (Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun d _ =>
      ((hc' a c).mul (hi c d)).mul (hc' b d))
  have : IsProbabilityMeasure (wishart k (n - l) T) := by
    unfold wishart normalDataMatrix
    exact Measure.isProbabilityMeasure_map hgram.aemeasurable
  refine MathlibGap.map_prod_eq_prod_of_ae_fibre _ _ _ hS (hc.prodMk (hgram.comp measurable_snd)) ?_
  filter_upwards [P2mLib.MuirheadGram.gram_det_ae_ne_zero l n hln T2 hT2] with Z hZ
  have hcZ : Measurable fun E : Fin n → EuclideanSpace ℝ (Fin k) => crossProd E Z :=
    hc.comp measurable_prodMk_right
  have hSZ : Measurable fun E : Fin n → EuclideanSpace ℝ (Fin k) => (gramSchur E Z, crossProd E Z) :=
    (hS.prodMk hc).comp measurable_prodMk_right
  have key := congrArg (Measure.map (Prod.map id fun c => (c, gram Z))) (fixed_Z2_indep k l n hln T hT Z hZ)
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    Measure.map_map (by fun_prop) hcZ, Measure.map_map (by fun_prop) hSZ] at key
  exact key

end MuirheadMST

end Solutions_Lib_MuirheadFubini

open MeasureTheory ProbabilityTheory

namespace SchurAssembly

open MuirheadMST

lemma measurable_gram {n m : ℕ} :
    Measurable (gram : (Fin n → EuclideanSpace ℝ (Fin m)) → Fin m → Fin m → ℝ) := by
  unfold gram; fun_prop

/-- Matrix inversion, as a map on `p × p` arrays. -/
lemma measurable_shift {k l n : ℕ} (B : Matrix (Fin k) (Fin l) ℝ) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × (Fin n → EuclideanSpace ℝ (Fin l)) =>
      fun i => shiftRow B (p.1 i) (p.2 i)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun a => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · simp only [Fin.addCases_left]
    fun_prop
  · simp only [Fin.addCases_right]
    fun_prop

lemma measurable_split {k l n : ℕ} (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) :
    Measurable (fun Z : Fin n → EuclideanSpace ℝ (Fin (k + l)) =>
      (fun i => rowRes S (Z i), fun i => rowLow (Z i))) := by
  unfold rowRes rowLow
  fun_prop

lemma measurable_cross_pair {k l n : ℕ} :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × (Fin n → EuclideanSpace ℝ (Fin l)) =>
      (crossProd p.1 p.2, gram p.2)) := by
  unfold crossProd gram
  fun_prop

lemma measurable_gramSchur_triple {k l n : ℕ} :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × (Fin n → EuclideanSpace ℝ (Fin l)) =>
      (gramSchur p.1 p.2, (crossProd p.1 p.2, gram p.2))) := by
  have hinv : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × (Fin n → EuclideanSpace ℝ (Fin l)) =>
      Matrix.of.symm (Matrix.of (gram p.2))⁻¹) :=
    (MathlibGap.measurable_inv_arr l).comp (measurable_gram.comp measurable_snd)
  refine Measurable.prodMk (measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_)
    measurable_cross_pair
  have hc := measurable_cross_pair (k := k) (l := l) (n := n)
  have hcab : ∀ a c, Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) ×
      (Fin n → EuclideanSpace ℝ (Fin l)) => crossProd p.1 p.2 a c) :=
    fun a c => (measurable_pi_apply c).comp ((measurable_pi_apply a).comp (measurable_fst.comp hc))
  have hi : ∀ c d, Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) ×
      (Fin n → EuclideanSpace ℝ (Fin l)) => (Matrix.of (gram p.2))⁻¹ c d) :=
    fun c d => (measurable_pi_apply d).comp ((measurable_pi_apply c).comp hinv)
  have hg : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) ×
      (Fin n → EuclideanSpace ℝ (Fin l)) => gram p.1 a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_gram.comp measurable_fst))
  simp only [gramSchur]
  exact hg.sub (Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun d _ =>
    ((hcab a c).mul (hi c d)).mul (hcab b d))

lemma measurable_affine {k l : ℕ} (B : Matrix (Fin k) (Fin l) ℝ) :
    Measurable (fun q : (Fin k → Fin l → ℝ) × (Fin l → Fin l → ℝ) =>
      (Matrix.of.symm (Matrix.of q.1 + B * Matrix.of q.2), q.2)) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_)
    measurable_snd
  simp only [Matrix.of_symm_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop

end SchurAssembly

open SchurAssembly MuirheadMST in
theorem solution (k l n : ℕ) (hn : k + l ≤ n)
    (S : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) (hS : S.PosDef) :
    (wishart (k + l) n S).map
        (fun A => (Matrix.of.symm (schur11 (Matrix.of A)),
          (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A))))) =
      (wishart k (n - l) (schur11 S)).prod
        ((wishart (k + l) n S).map
          (fun A => (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A))))) := by
  set B := block12 S * (block22 S)⁻¹
  set μE := Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (schur11 S)
  set μZ := Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin l)) (block22 S)
  have hT : (schur11 S).PosDef := by
    rw [← block11_inv_inv k l S hS]
    exact (hS.inv.submatrix (Fin.castAdd_injective k l)).inv
  have hT2 : (block22 S).PosDef := hS.submatrix (Fin.natAdd_injective l k)
  -- The row law, rebuilt from its regression split.
  have hlaw : (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin (k + l))) S) =
      (μE.prod μZ).map (fun p => fun i => shiftRow B (p.1 i) (p.2 i)) := by
    rw [← block_split k l n S hS, Measure.map_map (measurable_shift B) (measurable_split S)]
    convert (Measure.map_id).symm
    funext Z i
    exact shiftRow_rowRes_rowLow S (Z i)
  have hW : wishart (k + l) n S =
      (μE.prod μZ).map (fun p => gram fun i => shiftRow B (p.1 i) (p.2 i)) := by
    rw [wishart, normalDataMatrix, hlaw, Measure.map_map measurable_gram (measurable_shift B)]
    rfl
  have hdet : ∀ᵐ p ∂(μE.prod μZ), (Matrix.of (gram p.2)).det ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae
      (P2mLib.MuirheadGram.gram_det_ae_ne_zero l n (by omega) _ hT2)
  have hG : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin k)) × (Fin n → EuclideanSpace ℝ (Fin l)) =>
      gram fun i => shiftRow B (p.1 i) (p.2 i)) := measurable_gram.comp (measurable_shift B)
  have hfub : (μE.prod μZ).map (fun p => (gramSchur p.1 p.2, (crossProd p.1 p.2, gram p.2))) =
      (wishart k (n - l) (schur11 S)).prod ((μE.prod μZ).map (fun p => (crossProd p.1 p.2, gram p.2))) :=
    fubini_schur k l n (by omega) _ hT _ hT2
  have hWp : IsProbabilityMeasure (wishart k (n - l) (schur11 S)) := by
    rw [wishart, normalDataMatrix]
    exact Measure.isProbabilityMeasure_map measurable_gram.aemeasurable
  have hνp : IsProbabilityMeasure ((μE.prod μZ).map (fun p => (crossProd p.1 p.2, gram p.2))) :=
    Measure.isProbabilityMeasure_map measurable_cross_pair.aemeasurable
  have hpair : (wishart (k + l) n S).map
      (fun A => (Matrix.of.symm (block12 (Matrix.of A)), Matrix.of.symm (block22 (Matrix.of A)))) =
      ((μE.prod μZ).map (fun p => (crossProd p.1 p.2, gram p.2))).map
        (fun q => (Matrix.of.symm (Matrix.of q.1 + B * Matrix.of q.2), q.2)) := by
    rw [hW, Measure.map_map measurable_block_pair hG,
      Measure.map_map (measurable_affine B) measurable_cross_pair]
    congr 1
    funext p
    simp [block12_gram_shift, block22_gram_shift]
  rw [hpair, hW, Measure.map_map ((measurable_schur11_arr k l).prodMk measurable_block_pair) hG]
  calc _ = (μE.prod μZ).map (Prod.map id (fun q : (Fin k → Fin l → ℝ) × (Fin l → Fin l → ℝ) =>
          (Matrix.of.symm (Matrix.of q.1 + B * Matrix.of q.2), q.2)) ∘
          fun p => (gramSchur p.1 p.2, (crossProd p.1 p.2, gram p.2))) := by
        refine Measure.map_congr ?_
        filter_upwards [hdet] with p hp
        simp [block12_gram_shift, block22_gram_shift, schur11_gram_shift _ _ _ hp]
    _ = _ := by
      rw [← Measure.map_map (measurable_id.prodMap (measurable_affine B)) measurable_gramSchur_triple,
        hfub, ← Measure.map_prod_map _ _ measurable_id (measurable_affine B), Measure.map_id]
