-- Prove2me | solution 1 for GlobalTheory.LevelCompare.comp_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:17:50.893128+00:00
-- url     : https://prove2.me/submissions/35ccda90-f78d-4db3-806e-1c1d6cdd3f77

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_a0.hex_2d.Thm_GlobalTheory_LevelCompare_map_mem_mulSub
import Theorems.hex_04.hex_99.Thm_GlobalTheory_LevelCompare_tmul_mem_mulSub
import Theorems.hex_1a.hex_2c.Thm_GlobalTheory_LevelCompare_endo_ext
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
namespace GlobalTheory.LevelCompare
theorem _root_.solution {f f' : ℕ → D.La →ₗ[𝓞 E] D.La} {φ φ' : Lhat D →ₗ[Zhat] Lhat D}
    (h : ∀ n, 0 < n → ∀ a, φ (1 ⊗ₜ a) - 1 ⊗ₜ f n a ∈ mulSub D n)
    (h' : ∀ n, 0 < n → ∀ a, φ' (1 ⊗ₜ a) - 1 ⊗ₜ f' n a ∈ mulSub D n)
    (e : ∀ n, 0 < n → ∀ a, D.ModN n (f n (f' n a) - a)) : φ ∘ₗ φ' = LinearMap.id :=
  endo_ext fun n hn a => by
    convert Submodule.add_mem _ (Submodule.add_mem _ (map_mem_mulSub φ (h' n hn a)) (h n hn (f' n a)))
      (tmul_mem_mulSub (e n hn a)) using 1
    simp [TensorProduct.tmul_sub]
end GlobalTheory.LevelCompare
