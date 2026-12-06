-- Prove2me | solution 1 for GlobalTheory.MtInProd.cutMat_mul_compl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:42:30.717684+00:00
-- url     : https://prove2.me/submissions/1f568607-e139-40f4-848e-31d1452cbe98

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProdLevelStdFrameTwoBlockUnipotentLevel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem solution {e : R} (he : e * e = e) (M : Matrix (Fin n) (Fin n) R) :
    cutMat e M * cutMat (1 - e) M = M := by
  have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h3 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  have h4 : 1 - (1 - e) = e := by ring
  simp only [cutMat, h4, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, Matrix.one_mul, Matrix.mul_one, h1, h2, h3, he, zero_smul, zero_add,
    add_zero, ← add_smul, sub_add_cancel, one_smul]
