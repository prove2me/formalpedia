-- Prove2me | solution 1 for GlobalTheory.Mem.Dil.le_val_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:00:49.958487+00:00
-- url     : https://prove2.me/submissions/20285e0b-9e30-40bb-979e-0bebf1c16189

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
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {π : 𝓞 E} (h2 : π ∉ P.asIdeal ^ 2) {z : P.adicCompletion E}
    (hz : Valued.v z < 1) : Valued.v z ≤ Valued.v (algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E π)) := by
  rw [valued_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
  have h3 : ¬ P.intValuation π ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := fun h =>
    h2 ((P.intValuation_le_pow_iff_mem π 2).1 h)
  rw [not_le] at h3
  rcases eq_or_ne (Valued.v z) 0 with h0 | h0
  · rw [h0]; exact zero_le'
  have hp : P.intValuation π ≠ 0 := (lt_of_le_of_lt zero_le' h3).ne'
  rw [← WithZero.exp_log h0] at hz ⊢
  rw [← WithZero.exp_log hp] at h3 ⊢
  rw [WithZero.exp_lt_exp] at h3
  rw [WithZero.exp_le_exp]
  have h4 : WithZero.log (Valued.v z) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_zero]; exact hz
  push_cast at h3
  omega
end GlobalTheory.Mem.Dil
