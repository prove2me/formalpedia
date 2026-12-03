-- Prove2me | solution 1 for Formalism.HC.D7.no_root_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:20:30.092987+00:00
-- url     : https://prove2.me/submissions/18735900-0f66-44e2-829d-15137f8c5fa9

import Definitions.hex_55.hex_05.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSym
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_7f.hex_71.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_EqOfPowEqOne
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_1b.hex_2b.Thm_Formalism_FrobeniusOrbits_HostHyp_toHypOdd
import Theorems.hex_98.hex_4e.Thm_Formalism_FrobeniusOrbits_Mu_mu_le_ram
import Theorems.hex_24.hex_4d.Thm_Formalism_FrobeniusOrbits_Mu_mu_mem_pow
import Theorems.hex_d6.hex_91.Thm_Formalism_FrobeniusOrbits_Mu_mu_ram_bound
import Theorems.hex_69.hex_3c.Thm_Formalism_TwoAdicCyclotomicDecomposition_HypQD_toHypOdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.HC Formalism.HC.D7
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable {e q d : ℕ} (hH : HostHyp q d) {L : Type} [Field L] [NumberField L] {ζ a b : L}
  (h : IsLayer (e + 2) q d ζ a b)
include hH h
namespace Formalism.HC.D7
theorem _root_.solution (η : L) (hη : IsPrimitiveRoot η d) : False := by
  have : Fact d.Prime := ⟨hH.2.1⟩
  obtain ⟨Q, hQp, hQl, -⟩ := exists_prime_mem L d hH.2.1
  have hge := Mu.mu_le_ram d Q (d - 1) (Mu.mu_mem_pow d Q η hη)
  have hd := hH.2.2.2.1
  have hle := (Mu.mu_ram_bound hH.toHypOdd h d (by omega) Q).1
  omega
end Formalism.HC.D7
