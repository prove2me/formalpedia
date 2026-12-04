-- Prove2me | solution 1 for GlobalTheory.PstLine.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:40:16.991482+00:00
-- url     : https://prove2.me/submissions/8a9307df-eeff-4db9-bb43-566414ffafa8

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PstLine
theorem _root_.solution (L₁ L₂ : FinExt l) {a : ℕ} (v : Fin a → Om l) :
    ∃ L : FinExt l, L₁.1 ≤ L.1 ∧ L₂.1 ≤ L.1 ∧ ∀ j, v j ∈ L.1 := by
  have := fun j => (adjExt (v j)).2
  refine ⟨supExt (supExt L₁ L₂) ⟨⨆ j, (adjExt (v j)).1, inferInstance⟩, ?_, ?_, fun j => ?_⟩
  · exact le_sup_of_le_left (le_sup_left (a := L₁.1) (b := L₂.1))
  · exact le_sup_of_le_left (le_sup_right (a := L₁.1) (b := L₂.1))
  · exact (le_sup_of_le_right (le_iSup (fun j => (adjExt (v j)).1) j) :
      (adjExt (v j)).1 ≤ (supExt L₁ L₂).1 ⊔ ⨆ j, (adjExt (v j)).1) (mem_adjExt (v j))
end GlobalTheory.PstLine
