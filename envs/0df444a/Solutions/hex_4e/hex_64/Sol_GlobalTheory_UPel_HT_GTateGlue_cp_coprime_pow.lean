-- Prove2me | solution 1 for GlobalTheory.UPel.HT.GTateGlue.cp_coprime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:55.917057+00:00
-- url     : https://prove2.me/submissions/44c36d74-9dca-4153-9aca-2d4701b143e6

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCommutatorPairingConstHolomorphicFamilyAn
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationFormPrimitive
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicSectionOfAnalytic
import Theorems.hex_b6.hex_8c.Thm_GlobalTheory_UPel_HT_GTateGlue_cp_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.GTateGlue
variable {G : Type} [CommGroup G]
variable (p : ℕ) [hp : Fact p.Prime]
namespace GlobalTheory.UPel.HT.GTateGlue
theorem _root_.solution {n : ℕ} (hn : 0 < n) : (cp p n).Coprime (p ^ n.factorization p) :=
  (cp_coprime p hn).pow_right _
end GlobalTheory.UPel.HT.GTateGlue
