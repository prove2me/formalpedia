-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_endo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:31.480649+00:00
-- url     : https://prove2.me/submissions/a8acc464-d1c1-4d88-8623-0e819d195a01

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_LevelCompare_eq_zero_of_mem
import Theorems.hex_00.hex_05.Thm_GlobalTheory_LevelCompare_exists_limit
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
theorem _root_.solution (f : ℕ → D.La →ₗ[𝓞 E] D.La)
    (hf : ∀ n m, 0 < n → 0 < m → ∀ a, D.ModN n (f (n * m) a - f n a)) :
    ∃ φ : Lhat D →ₗ[Zhat] Lhat D, ∀ n, 0 < n → ∀ a, φ (1 ⊗ₜ a) - 1 ⊗ₜ f n a ∈ mulSub D n := by
  choose x hx using fun a => exists_limit (fun n => f n a) fun n m hn hm => hf n m hn hm a
  let χ : D.La →+ Lhat D := AddMonoidHom.mk' x fun a b => sub_eq_zero.1 (eq_zero_of_mem fun n hn => by
    convert Submodule.sub_mem _ (hx (a + b) n hn) (Submodule.add_mem _ (hx a n hn) (hx b n hn)) using 1
    rw [map_add, TensorProduct.tmul_add]; abel)
  exact ⟨LinearMap.liftBaseChange Zhat χ.toIntLinearMap, fun n hn a => by simpa [χ] using hx a n hn⟩
end GlobalTheory.LevelCompare
