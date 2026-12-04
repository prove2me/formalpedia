-- Prove2me | solution 1 for GlobalTheory.Mem.Dil.val_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:01:15.514106+00:00
-- url     : https://prove2.me/submissions/8535f899-c95b-4e38-8360-79cd53d54489

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Dil
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {π : 𝓞 E} (h : π ∉ P.asIdeal) :
    Valued.v (algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E π)) = 1 := by
  rw [valued_algebraMap]
  exact le_antisymm (P.valuation_le_one π) (not_lt.1 fun h' => h ((P.valuation_lt_one_iff_mem π).1 h'))
end GlobalTheory.Mem.Dil
