-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:58:48.27702+00:00
-- url     : https://prove2.me/submissions/8ff6c743-c65a-4736-b69e-3e269e3dc380

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_71.hex_0c.Thm_GlobalTheory_LevelCompare_mulSub_le
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_LevelCompare_exists_approx
import Theorems.hex_33.hex_f8.Thm_GlobalTheory_LevelCompare_map_mem_hatSub
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution {u u' : Lhat D ≃ₗ[Zhat] Lhat D} (hu : ∀ c x, u (hatMul D c x) = hatMul D c (u x)) {n : ℕ}
    (hn : 0 < n) {𝔞 : Ideal (𝓞 E)} (h𝔞 : (n : 𝓞 E) ∈ 𝔞) {a b : D.La}
    (h : (u * u') (1 ⊗ₜ a) - 1 ⊗ₜ b ∈ hatSub D 𝔞) :
    ∃ c : D.La, u' (1 ⊗ₜ a) - 1 ⊗ₜ c ∈ hatSub D 𝔞 ∧ u (1 ⊗ₜ c) - 1 ⊗ₜ b ∈ hatSub D 𝔞 := by
  obtain ⟨c, hc⟩ := exists_approx hn (u' (1 ⊗ₜ a))
  refine ⟨c, mulSub_le h𝔞 hc, ?_⟩
  convert Submodule.sub_mem _ h (map_mem_hatSub hu (mulSub_le h𝔞 hc)) using 1
  simp
end GlobalTheory.LevelCompare
