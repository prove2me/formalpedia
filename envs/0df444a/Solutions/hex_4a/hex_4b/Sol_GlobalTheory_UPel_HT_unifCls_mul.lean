-- Prove2me | solution 1 for GlobalTheory.UPel.HT.unifCls_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:13:07.259489+00:00
-- url     : https://prove2.me/submissions/e5dcf148-8523-49e6-88e5-515ba6acca53

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {g : ℕ} {Q : Type} [CommGroup Q] {L : Type} [AddCommGroup L]
  (e : (Fin g → ℂ) → Q) (P : L →+ (Fin g → ℂ))
namespace GlobalTheory.UPel.HT
theorem _root_.solution (hadd : ∀ z w, e (z + w) = e z * e w) (n : ℕ) (v v' : L) :
    e ((n : ℂ)⁻¹ • P (v + v')) = e ((n : ℂ)⁻¹ • P v) * e ((n : ℂ)⁻¹ • P v') := by
  rw [map_add, smul_add, hadd]
end GlobalTheory.UPel.HT
