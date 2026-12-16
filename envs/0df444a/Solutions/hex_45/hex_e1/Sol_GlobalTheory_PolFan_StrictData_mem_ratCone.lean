-- Prove2me | solution 1 for GlobalTheory.PolFan.StrictData.mem_ratCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:19.704819+00:00
-- url     : https://prove2.me/submissions/c1f8f1b4-6579-41bf-be98-03f31b71d6ee

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StrictData
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.PolFan.StrictData
theorem _root_.solution {m : ℕ} {u : Fin m → LinearMap.BilinForm ℤ X} {β : LinearMap.BilinForm ℤ X} :
    β ∈ ratCone u ↔ ∃ k : ℕ, 0 < k ∧ k • β ∈ AddSubmonoid.closure (Set.range u) := Iff.rfl
end GlobalTheory.PolFan.StrictData
