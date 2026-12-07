-- Prove2me | solution 1 for GlobalTheory.IndLineGL.MidColumn.swapBlocks_mulSingle_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:40.181038+00:00
-- url     : https://prove2.me/submissions/dd740e36-cb73-4192-8107-df0158083512

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL.MidColumn
theorem _root_.solution (b : Bool → Fin 3 → ℕ) (L : ∀ i, GL (Fin (b i 1)) k) (i : Bool) :
    swapBlocks k (fun i j => Fin (b i j)) (Pi.mulSingle (M := fun j : Fin 3 => Levi k fun i => Fin (b i j)) 1 L) i =
      Pi.mulSingle (M := fun j : Fin 3 => GL (Fin (b i j)) k) 1 (L i) := by
  funext j
  show (Pi.mulSingle (M := fun j : Fin 3 => Levi k fun i => Fin (b i j)) 1 L) j i = _
  by_cases hj : j = 1
  · subst hj
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj]
    rfl
end GlobalTheory.IndLineGL.MidColumn
