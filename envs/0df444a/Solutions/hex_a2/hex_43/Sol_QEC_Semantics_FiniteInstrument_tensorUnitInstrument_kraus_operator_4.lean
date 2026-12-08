-- Prove2me | solution 4 for QEC.Semantics.FiniteInstrument.tensorUnitInstrument_kraus_operator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:41.480061+00:00
-- url     : https://prove2.me/submissions/5ba4bfa3-77d9-46b0-9fef-ca13bbc2a1c3

import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_39.hex_64.Def_QEC_Semantics_Instruments_Sequential_Composition
set_option autoImplicit false
universe u v w x y
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder TensorProduct
noncomputable section
open QEC.Semantics.FiniteInstrument
variable {κ : Type v} [Fintype κ]
variable {Ω : Type w} [Fintype Ω]
variable {κ' : Type x} [Fintype κ']
variable {Ξ : Ω → Type y} [∀ outcome, Fintype (Ξ outcome)]
variable {H K L : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
variable [NormedAddCommGroup L] [InnerProductSpace Complex L] [FiniteQuantumSystem L]
theorem solution :
    tensorUnitInstrument.kraus.operator PUnit.unit = 1 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold tensorUnitInstrument.kraus.operator; try unfold PUnit.unit; first | rfl | ring | abel | norm_num | simp_all | grind)
