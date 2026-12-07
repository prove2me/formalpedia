-- Prove2me | solution 1 for GlobalTheory.WeilSmallAct.infOne_smul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:12:15.684645+00:00
-- url     : https://prove2.me/submissions/2611929e-cdc7-4244-afe1-8674846fcd99

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
import Theorems.hex_f6.hex_c9.Thm_GlobalTheory_WeilSmallAct_infOne_smul_tensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {d : ℕ} (A : Matrix (Fin d) (Fin d) (AE F E))
    (h : A.map (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) = 1) : infOne F • (A - 1) = 0 := by
  ext i j
  rw [Matrix.smul_apply, Matrix.zero_apply, infOne_smul_tensor, Matrix.sub_apply, map_sub]
  have hij := congrFun (congrFun h i) j
  rw [Matrix.map_apply] at hij
  rw [hij, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
