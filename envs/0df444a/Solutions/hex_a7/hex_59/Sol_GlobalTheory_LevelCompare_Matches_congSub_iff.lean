-- Prove2me | solution 1 for GlobalTheory.LevelCompare.Matches.congSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:17:45.254269+00:00
-- url     : https://prove2.me/submissions/9b70259a-5543-4671-bd44-30ae353b7db6

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_f6.hex_85.Thm_GlobalTheory_LevelCompare_mem_of_tmul
import Theorems.hex_44.hex_b8.Thm_GlobalTheory_LevelCompare_Matches_congr_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelCompare
namespace Matches
theorem _root_.solution {g : Sim D} {u : Lhat D ≃ₗ[Zhat] Lhat D} (h : Matches g u) {n : ℕ} (hn : 0 < n)
    {𝔞 : Ideal (𝓞 E)} (h𝔞 : (n : 𝓞 E) ∈ 𝔞) :
    u ∈ congSub D 𝔞 ↔ ∀ a, g.f n a - a ∈ 𝔞 • (⊤ : Submodule (𝓞 E) D.La) :=
  ⟨fun k a => (h.congr_iff hn h𝔞 a a).1 (k _), fun k x =>
    mem_of_tmul (hatSub D 𝔞) (u.toLinearMap - LinearMap.id) (fun a => (h.congr_iff hn h𝔞 a a).2 (k a)) x⟩
end Matches
end GlobalTheory.LevelCompare
