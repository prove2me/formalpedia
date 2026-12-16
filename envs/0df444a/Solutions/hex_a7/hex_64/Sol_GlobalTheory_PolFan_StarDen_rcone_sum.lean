-- Prove2me | solution 1 for GlobalTheory.PolFan.StarDen.rcone_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:03:11.017343+00:00
-- url     : https://prove2.me/submissions/3866f4b5-c8f2-4a4b-87f1-26a80fb62e03

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLe
import Theorems.hex_41.hex_e9.Thm_GlobalTheory_PolFan_StarDen_rcone_add
import Theorems.hex_e5.hex_82.Thm_GlobalTheory_PolFan_StarDen_rcone_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarDen
variable {X : Type} [AddCommGroup X] {m m' : ℕ}
namespace GlobalTheory.PolFan.StarDen
theorem _root_.solution {γ : Fin m → LinearMap.BilinForm ℤ X} {ι : Type} (S : Finset ι) (f : ι → X →ₗ[ℤ] X →ₗ[ℤ] ℝ)
    (hf : ∀ i ∈ S, f i ∈ rcone γ) : ∑ i ∈ S, f i ∈ rcone γ :=
  Finset.sum_induction _ (· ∈ rcone γ) (fun _ _ => rcone_add) (rcone_zero γ) hf
end GlobalTheory.PolFan.StarDen
