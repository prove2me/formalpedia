-- Prove2me | solution 1 for TomamichelThesis.MinMax.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:14:32.80257+00:00
-- url     : https://prove2.me/submissions/83618d7a-4cb6-46c8-8ad8-7cf1c7634e24

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker

open TomamichelThesis.MinMax in
/-- `tr_{H''}((id ⊗ E)[M])_{ij} = Σ_{b,b'} M_{(i,b),(j,b')} (E†[1])_{b'b}`. -/
theorem tomA1_phi {h h' h'' κ : Type} [Fintype h] [Fintype h'] [Fintype h''] [Fintype κ]
    [DecidableEq h] [DecidableEq h''] (M : Matrix (h × h') (h × h') ℂ)
    (E : κ → Matrix h'' h' ℂ) :
    WildeQIT.partialTraceRight (krausMap (onRight (m := h) E) M) =
      Matrix.of fun i j => ∑ b, ∑ b', M (i, b) (j, b') * krausAdj E 1 b' b := by
  ext i j
  simp only [WildeQIT.partialTraceRight, krausMap, onRight, krausAdj, Matrix.of_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.mul_one]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, apply_ite star, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, k, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, b, 2, k]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring


/-- `tr_B M = Σ_{b,b'} M_{(i,b),(j,b')} 1_{b'b}`. -/
theorem tomA1_ptr {h h' : Type} [Fintype h'] [DecidableEq h'] (M : Matrix (h × h') (h × h') ℂ) :
    WildeQIT.partialTraceRight M =
      Matrix.of fun i j => ∑ b, ∑ b', M (i, b) (j, b') * (1 : Matrix h' h' ℂ) b' b := by
  ext i j
  simp [WildeQIT.partialTraceRight, Matrix.one_apply]

/-- The partial trace of a positive semidefinite matrix is positive semidefinite. -/
theorem tomA1_ptr_psd {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : Matrix (a × b) (a × b) ℂ) (hN : N.PosSemidef) :
    (WildeQIT.partialTraceRight N).PosSemidef := by
  let V : b → Matrix (a × b) a ℂ := fun c => Matrix.of fun x i => if x = (i, c) then 1 else 0
  have h : WildeQIT.partialTraceRight N = ∑ c, (V c)ᴴ * N * V c := by
    ext i j
    simp [WildeQIT.partialTraceRight, V, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, apply_ite star]
  rw [h]
  exact Matrix.posSemidef_sum _ fun c _ => hN.conjTranspose_mul_mul_same (V c)

open TomamichelThesis.MinMax in
theorem tomA1_kraus_psd {n n' κ : Type} [Fintype n] [Fintype n'] [Fintype κ]
    (E : κ → Matrix n' n ℂ) (M : Matrix n n ℂ) (hM : M.PosSemidef) : (krausMap E M).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ => hM.mul_mul_conjTranspose_same (E k)

open TomamichelThesis.MinMax in
theorem tomA1_main {h h' h'' κ : Type} [Fintype h] [Fintype h'] [Fintype h''] [Fintype κ]
    [DecidableEq h] [DecidableEq h'] [DecidableEq h'']
    (M : Matrix (h × h') (h × h') ℂ) (hM : M.PosSemidef) (E : κ → Matrix h'' h' ℂ) :
    (((opNorm (krausAdj E (1 : Matrix h'' h'' ℂ)) : ℝ) : ℂ) • WildeQIT.partialTraceRight M -
      WildeQIT.partialTraceRight (krausMap (onRight (m := h) E) M)).PosSemidef := by
  set P := krausAdj E (1 : Matrix h'' h'' ℂ) with hPdef
  have hPpsd : P.PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => Matrix.PosSemidef.one.conjTranspose_mul_mul_same (E k)
  have hsa : IsSelfAdjoint P := hPpsd.isHermitian
  have hle : P ≤ algebraMap ℝ (Matrix h' h' ℂ) ‖P‖ := IsSelfAdjoint.le_algebraMap_norm_self hsa
  have hnn : (0 : Matrix h' h' ℂ) ≤ algebraMap ℝ (Matrix h' h' ℂ) ‖P‖ - P := sub_nonneg.2 hle
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hnn
  have hent : ∀ b' b, (algebraMap ℝ (Matrix h' h' ℂ) ‖P‖ - P) b' b
      = krausAdj (fun _ : Unit => R) (1 : Matrix h' h' ℂ) b' b := by
    intro b' b
    rw [hR]
    simp [krausAdj, Matrix.star_eq_conjTranspose]
  have key : (((opNorm P : ℝ) : ℂ) • WildeQIT.partialTraceRight M -
      WildeQIT.partialTraceRight (krausMap (onRight (m := h) E) M)) =
      WildeQIT.partialTraceRight (krausMap (onRight (m := h) (fun _ : Unit => R)) M) := by
    rw [tomA1_phi, tomA1_phi, tomA1_ptr]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hent,
      Matrix.algebraMap_matrix_apply, Matrix.one_apply, opNorm]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [← hPdef]
    split_ifs <;> simp
    ring
  rw [key]
  exact tomA1_ptr_psd _ (tomA1_kraus_psd _ M hM)

open TomamichelThesis.MinMax in
theorem solution {h h' h'' κ : Type} [Fintype h] [Fintype h'] [Fintype h''] [Fintype κ]
    [DecidableEq h] [DecidableEq h'] [DecidableEq h'']
    (M : Matrix (h × h') (h × h') ℂ) (hM : M.PosSemidef) (E : κ → Matrix h'' h' ℂ) :
    (((opNorm (krausAdj E (1 : Matrix h'' h'' ℂ)) : ℝ) : ℂ) • WildeQIT.partialTraceRight M -
      WildeQIT.partialTraceRight (krausMap (onRight (m := h) E) M)).PosSemidef :=
  tomA1_main M hM E
