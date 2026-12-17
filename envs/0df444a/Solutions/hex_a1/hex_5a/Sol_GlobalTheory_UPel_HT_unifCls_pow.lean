-- Prove2me | solution 1 for GlobalTheory.UPel.HT.unifCls_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:32:04.714833+00:00
-- url     : https://prove2.me/submissions/d7608834-8b88-44c2-97f6-d97e6c096b14

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_5d.hex_00.Thm_GlobalTheory_UPel_HT_unifCls_exp_nsmul
import Theorems.hex_8f.hex_da.Thm_GlobalTheory_UPel_HT_unifCls_nsmul_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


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
theorem _root_.solution (hadd : ∀ z w, e (z + w) = e z * e w) (hker : ∀ z, e z = 1 ↔ z ∈ P.range)
    {n : ℕ} (hn : 0 < n) (v : L) : e ((n : ℂ)⁻¹ • P v) ^ n = 1 := by
  rw [← unifCls_exp_nsmul e hadd, unifCls_nsmul_inv hn]
  exact (hker _).2 ⟨v, rfl⟩
end GlobalTheory.UPel.HT
