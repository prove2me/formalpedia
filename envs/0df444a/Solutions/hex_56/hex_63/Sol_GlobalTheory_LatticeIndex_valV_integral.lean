-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.valV_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:59.996836+00:00
-- url     : https://prove2.me/submissions/b4a9db47-48b0-4ea4-873a-d1580269aaf5

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
namespace GlobalTheory.LatticeIndex
theorem _root_.solution (T : CDVR) {x : T.Fr} (hx : IsIntegral ℤ x) : valV T.V x ≤ 1 := by
  unfold valV
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := T.V))
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ y
end GlobalTheory.LatticeIndex
