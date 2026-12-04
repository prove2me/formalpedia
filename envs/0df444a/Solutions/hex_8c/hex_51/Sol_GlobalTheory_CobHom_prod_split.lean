-- Prove2me | solution 1 for GlobalTheory.CobHom.prod_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:40.053402+00:00
-- url     : https://prove2.me/submissions/a3ed1bd9-bfb2-47b6-9679-fd4397ee0a3e

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawLinearCoeffAdditive
import Definitions.hex_f1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryEqAdditiveLeadingTerms
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
open GlobalTheory GlobalTheory.CobHom
open GlobalTheory.HomogCob
variable {R : Type} [CommRing R]
namespace GlobalTheory.CobHom
theorem _root_.solution {d : ℕ} (f g : Fin d → ℕ) (j : Fin d) (hfg : ∀ s, s ≠ j → f s = g s) :
    ∏ s, f s = f j * ∏ s ∈ Finset.univ.erase j, g s := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  congr 1
  exact Finset.prod_congr rfl fun s hs => hfg s (Finset.ne_of_mem_erase hs)
end GlobalTheory.CobHom
