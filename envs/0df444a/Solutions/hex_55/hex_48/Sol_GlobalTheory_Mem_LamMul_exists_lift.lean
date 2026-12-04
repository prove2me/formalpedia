-- Prove2me | solution 1 for GlobalTheory.Mem.LamMul.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:36:00.424151+00:00
-- url     : https://prove2.me/submissions/ff1aa562-4c82-4480-b575-f1502b46b659

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LamMul
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (O : Subring F) (ε : Γ)
variable {v O ε}
omit [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.Mem.LamMul
theorem _root_.solution {n : ℕ} {k : GL (Fin n) F} (hk : k ∈ GLint O n) :
    ∃ K : Matrix (Fin n) (Fin n) O, (k : Matrix (Fin n) (Fin n) F) = K.map O.subtype ∧ IsUnit K.det := by
  let K : Matrix (Fin n) (Fin n) O := fun i j => ⟨(k : Matrix (Fin n) (Fin n) F) i j, hk.1 i j⟩
  let K' : Matrix (Fin n) (Fin n) O := fun i j => ⟨((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j, hk.2 i j⟩
  have e : (k : Matrix (Fin n) (Fin n) F) = K.map O.subtype := by ext i j; rfl
  have e' : ((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = K'.map O.subtype := by ext i j; rfl
  refine ⟨K, e, Matrix.isUnit_det_of_right_inverse (B := K') ?_⟩
  apply Matrix.map_injective (f := O.subtype) Subtype.val_injective
  show (K * K').map O.subtype = (1 : Matrix (Fin n) (Fin n) O).map O.subtype
  rw [Matrix.map_mul, ← e, ← e', ← Units.val_mul, mul_inv_cancel, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl
end GlobalTheory.Mem.LamMul
