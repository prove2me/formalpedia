-- Prove2me | solution 1 for GlobalTheory.MtInProd.cut_mul_cut
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:42:31.209631+00:00
-- url     : https://prove2.me/submissions/5cee797e-6115-4854-b3e8-28786017e6e1

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProdLevelStdFrameTwoBlockUnipotentLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtInProd
open ReciprocityTheory.Aut
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (g : GA L n) :
    cutGA (eA_mul v) (conj_eA v) g * cutGA (one_sub_eA_mul v) (conj_one_sub_eA v) g = g := by
  apply Subtype.ext
  apply Units.ext
  show cutMat (eA L v) (g.1 : Matrix (Fin n) (Fin n) (AL L)) *
      cutMat (1 - eA L v) (g.1 : Matrix (Fin n) (Fin n) (AL L)) = g.1
  have he : eA L v * eA L v = eA L v := eA_mul v
  have h1 : eA L v * (1 - eA L v) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - eA L v) * eA L v = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h3 : (1 - eA L v) * (1 - eA L v) = 1 - eA L v := by
    rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  have h4 : 1 - (1 - eA L v) = eA L v := by ring
  simp only [cutMat, h4, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, Matrix.one_mul, Matrix.mul_one, h1, h2, h3, he, zero_smul, zero_add,
    add_zero, ← add_smul, sub_add_cancel, one_smul]
