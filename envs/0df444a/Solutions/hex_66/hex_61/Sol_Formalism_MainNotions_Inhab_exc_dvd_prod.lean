-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.exc_dvd_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:32.372204+00:00
-- url     : https://prove2.me/submissions/aceb7172-3a53-40b0-bc96-68ac2fe62e15

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {g e l : ℕ} (hg : 1 ≤ g) (h1 : 1 ≤ e) (h9 : e ≤ 9) (h : Formalism.CyclotomicNorms.Exc g e l) :
    l ∣ ∏ i ∈ Finset.range 9, (g ^ (i + 1) - 1) := by
  have hv : padicValNat l (g ^ e - 1) ≠ 0 := by
    intro h0
    have h2 := h.2
    rw [h0, mul_zero, pow_zero] at h2
    have := Nat.one_le_pow e g hg
    omega
  have h3 : g ^ e - 1 ∣ ∏ i ∈ Finset.range 9, (g ^ (i + 1) - 1) := by
    have := Finset.dvd_prod_of_mem (fun i => g ^ (i + 1) - 1) (Finset.mem_range.2 (show e - 1 < 9 by omega))
    rwa [Nat.sub_add_cancel h1] at this
  exact ((dvd_pow_self l hv).trans pow_padicValNat_dvd).trans h3
end Formalism.MainNotions.Inhab
