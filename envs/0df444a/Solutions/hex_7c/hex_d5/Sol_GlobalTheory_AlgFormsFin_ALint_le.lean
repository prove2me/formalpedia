-- Prove2me | solution 1 for GlobalTheory.AlgFormsFin.ALint_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:26:08.73929+00:00
-- url     : https://prove2.me/submissions/fd72b154-1c66-4799-9589-59c074c4e7d0

import Mathlib
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgFormsFin
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation3 "L⁺" => NumberField.maximalRealSubfield L
namespace GlobalTheory.AlgFormsFin
theorem _root_.solution : ReciprocityTheory.Aut.ALint L ≤ Formalism.MainNotions.S.IntAf (L⁺) L := by
  rw [ReciprocityTheory.Aut.ALint, Subring.closure_le]
  rintro x (⟨y, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact Subring.subset_closure (Or.inl ⟨⟨(y : L), y, rfl⟩, rfl⟩)
  · exact Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)
end GlobalTheory.AlgFormsFin
