-- Prove2me | solution 1 for GlobalTheory.VolMaxK.emb_surj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:01:03.689621+00:00
-- url     : https://prove2.me/submissions/6ae7ffd0-8c96-4f31-a93e-a0520d3b3aa1

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_9b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProd
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_VolMaxK_blk_inj
import Theorems.hex_79.hex_25.Thm_GlobalTheory_VolMaxK_exists_allPos
import Theorems.hex_33.hex_9f.Thm_GlobalTheory_VolMaxK_uMat_emb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
end GlobalTheory.VolMaxK
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
private theorem eq_of_submatrix_equiv_symm_eq (e : Fin p ⊕ Fin q ≃ Fin n) {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (h : X.submatrix e.symm e.symm = Y.submatrix e.symm e.symm) : X = Y := by
  have h' := congrArg (fun Z => Z.submatrix e e) h
  simpa [submatrix_submatrix] using h'
end GlobalTheory.VolMaxK
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
theorem solution {ε : Fin n → Bool} (e : Fin p ⊕ Fin q ≃ Fin n) (hJ : Jm ε = blk e 1 (-1))
    (k : UJ ε) (hk : k ∈ maxK ε) : ∃ x, emb e hJ x = k := by
  have hu : (uMat k)ᴴ * uMat k = 1 := hk
  have hJk : (uMat k)ᴴ * Jm ε * uMat k = Jm ε := k.2
  have hu' : uMat k * (uMat k)ᴴ = 1 := mul_eq_one_comm.mp hu
  have hc : Jm ε * uMat k = uMat k * Jm ε := by
    calc Jm ε * uMat k = (uMat k * (uMat k)ᴴ) * Jm ε * uMat k := by rw [hu', Matrix.one_mul]
      _ = uMat k * ((uMat k)ᴴ * Jm ε * uMat k) := by simp only [Matrix.mul_assoc]
      _ = uMat k * Jm ε := by rw [hJk]
  set M := (uMat k).submatrix e e with hMdef
  have hK : uMat k = (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).submatrix e.symm e.symm := by
    rw [fromBlocks_toBlocks, hMdef, submatrix_submatrix]
    simp
  rw [hJ, hK] at hc
  unfold blk at hc
  rw [submatrix_mul_equiv, submatrix_mul_equiv] at hc
  have hc2 := eq_of_submatrix_equiv_symm_eq e hc
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hc2
  obtain ⟨-, hB, hC, -⟩ := hc2
  have hB0 : M.toBlocks₁₂ = 0 := by
    ext i j
    have h := congrFun (congrFun hB i) j
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, Matrix.mul_neg,
      Matrix.mul_one, Matrix.neg_apply] at h
    simp only [Matrix.zero_apply]
    linear_combination h / 2
  have hC0 : M.toBlocks₂₁ = 0 := by
    ext i j
    have h := congrFun (congrFun hC i) j
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_one, Matrix.neg_apply] at h
    simp only [Matrix.zero_apply]
    linear_combination -h / 2
  have hK' : uMat k = blk e M.toBlocks₁₁ M.toBlocks₂₂ := by
    rw [hK, hB0, hC0]
    rfl
  have hgh := hu
  rw [hK', blk_ct, blk_mul, ← blk_one e] at hgh
  obtain ⟨hg1, hh1⟩ := blk_inj e hgh
  obtain ⟨x1, hx1⟩ := exists_allPos _ hg1
  obtain ⟨x2, hx2⟩ := exists_allPos _ hh1
  refine ⟨(x1, x2), ?_⟩
  apply Subtype.ext
  apply Units.ext
  show uMat (emb e hJ (x1, x2)) = uMat k
  rw [uMat_emb, hK']
  simp only [hx1, hx2]
