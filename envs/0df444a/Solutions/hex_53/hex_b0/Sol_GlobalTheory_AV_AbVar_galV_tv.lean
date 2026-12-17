-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.galV_tv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:56.92495+00:00
-- url     : https://prove2.me/submissions/c5066970-adc4-4142-a34c-9f1b92ca6bd1

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_65.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisActionStatement
import Definitions.hex_00.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPowerStatement
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TlLevSurjKer
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_57.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantIffFrobeniusCommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
variable {K : Type} [Field K] [Fintype K]
local notation "Fr" K => FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.AV.AbVar
theorem _root_.solution (A : AbVar K) (σ : Gal K) (t : Tl l A) : galV l A σ (tv l A t) = tv l A (galT l A σ t) := rfl
end GlobalTheory.AV.AbVar
