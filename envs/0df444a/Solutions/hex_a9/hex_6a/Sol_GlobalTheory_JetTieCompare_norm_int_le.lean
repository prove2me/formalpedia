-- Prove2me | solution 1 for GlobalTheory.JetTieCompare.norm_int_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:58:00.950313+00:00
-- url     : https://prove2.me/submissions/c64e7595-fc67-4743-a6f9-7b6c7a270192

import Mathlib
import Definitions.hex_41.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetEntries
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Theorems.hex_b6.hex_6e.Thm_GlobalTheory_JetTieCompare_mem_int_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.JetTieCompare
open GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetEntries (IsRBasis)
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.JetTieCompare
theorem _root_.solution {E : Type} [Field E] (ρ : E →+* ℂ_[p]) (x : 𝓞 E) : ‖ρ (x : E)‖ ≤ 1 := by
  have h : IsIntegral 𝓞_ℂ_[p] (ρ (x : E)) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) ρ (RingHom.ext_int _ _) x.isIntegral_coe
  exact (mem_int_iff _).1 ((PadicComplexInt.integers p).mem_of_integral h)
end GlobalTheory.JetTieCompare
