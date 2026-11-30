-- Prove2me | solution 1 for GlobalTheory.LevelCompare.Matches.congr_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:21:07.795566+00:00
-- url     : https://prove2.me/submissions/52166374-e9b6-426c-9ec3-92ce7519a94d

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_71.hex_0c.Thm_GlobalTheory_LevelCompare_mulSub_le
import Theorems.hex_7c.hex_b7.Thm_GlobalTheory_LevelCompare_tmul_mem_hatSub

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
    {𝔞 : Ideal (𝓞 E)} (h𝔞 : (n : 𝓞 E) ∈ 𝔞) (a b : D.La) :
    u (1 ⊗ₜ a) - 1 ⊗ₜ b ∈ hatSub D 𝔞 ↔ g.f n a - b ∈ 𝔞 • (⊤ : Submodule (𝓞 E) D.La) := by
  rw [← tmul_mem_hatSub hn h𝔞, TensorProduct.tmul_sub, ← sub_add_sub_cancel _ (1 ⊗ₜ g.f n a),
    Submodule.add_mem_iff_right _ (mulSub_le h𝔞 (h n hn a))]
end Matches
end GlobalTheory.LevelCompare
