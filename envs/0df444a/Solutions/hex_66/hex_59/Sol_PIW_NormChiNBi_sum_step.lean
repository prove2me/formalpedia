-- Prove2me | solution 1 for PIW.NormChiNBi.sum_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:10.396724+00:00
-- url     : https://prove2.me/submissions/cf64cb3f-baa9-47f8-9b9b-c4d52db021a1

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)
namespace PIW.NormChiNBi
theorem _root_.solution (g : ℕ) {ι : Type} [Fintype ι] (A B : ι → I.E ⊗[I.F] Af I.F)
    (h : ∀ a, ∃ t ∈ IntAf I.F I.E, A a = B a + (g : I.E ⊗[I.F] Af I.F) * t) :
    ∃ t ∈ IntAf I.F I.E, ∑ a, A a = ∑ a, B a + (g : I.E ⊗[I.F] Af I.F) * t := by
  choose t ht e using h
  exact ⟨∑ a, t a, sum_mem fun a _ => ht a, by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => e a⟩
end PIW.NormChiNBi
