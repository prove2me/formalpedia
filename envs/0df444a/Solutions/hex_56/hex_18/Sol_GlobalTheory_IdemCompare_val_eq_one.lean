-- Prove2me | solution 1 for GlobalTheory.IdemCompare.val_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:16.739598+00:00
-- url     : https://prove2.me/submissions/b0d17dd6-c73d-4774-b0b8-69434a6df21e

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_2d.hex_f4.Thm_GlobalTheory_IdemCompare_integer_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {O : ValuationSubring C} {τ : E →+* C} {w : HeightOneSpectrum (𝓞 E)}
    (hw : Induces O τ w) {s : 𝓞 E} (hs : s ∉ w.asIdeal) : O.valuation (τ (s : E)) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (integer_mem O τ s.isIntegral_coe))
    (not_lt.1 fun h => hs ((hw s).2 h))
end GlobalTheory.IdemCompare
