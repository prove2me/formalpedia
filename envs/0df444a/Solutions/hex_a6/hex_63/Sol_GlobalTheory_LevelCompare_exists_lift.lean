-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:58:46.673436+00:00
-- url     : https://prove2.me/submissions/9955c5f4-f4c1-4e9f-b68d-0a25e6eddfd8

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_a0.hex_2d.Thm_GlobalTheory_LevelCompare_map_mem_mulSub
import Theorems.hex_fc.hex_a7.Thm_GlobalTheory_LevelCompare_modN_iff
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_LevelCompare_exists_approx
import Theorems.hex_ee.hex_fa.Thm_GlobalTheory_LevelCompare_tmul_mem_mulSub_iff
import Theorems.hex_16.hex_61.Thm_GlobalTheory_LevelCompare_hatMul_tmul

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
theorem _root_.solution (φ : Lhat D →ₗ[Zhat] Lhat D) (hφ : ∀ c x, φ (hatMul D c x) = hatMul D c (φ x)) {n : ℕ}
    (hn : 0 < n) : ∃ f : D.La →ₗ[𝓞 E] D.La, ∀ a, φ (1 ⊗ₜ a) - 1 ⊗ₜ f a ∈ mulSub D n := by
  haveI := D.proj
  choose c hc using fun a : D.La => exists_approx hn (φ (1 ⊗ₜ a))
  let P := Ideal.span {(n : 𝓞 E)} • (⊤ : Submodule (𝓞 E) D.La)
  have key : ∀ u v : D.La, P.mkQ u = P.mkQ v ↔ (1 : Zhat) ⊗ₜ[ℤ] u - 1 ⊗ₜ v ∈ mulSub D n := fun u v => by
    rw [← TensorProduct.tmul_sub, tmul_mem_mulSub_iff hn, modN_iff]
    exact Submodule.Quotient.eq _
  let F : D.La →ₗ[𝓞 E] D.La ⧸ P :=
    { toFun := fun a => P.mkQ (c a)
      map_add' := fun a b => by
        rw [← map_add, key]
        convert Submodule.sub_mem _ (Submodule.add_mem _ (hc a) (hc b)) (hc (a + b)) using 1
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add]; abel
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← map_smul, key]
        convert Submodule.sub_mem _ (map_mem_mulSub (hatMul D r) (hc a)) (hc (r • a)) using 1
        rw [map_sub, ← hφ, hatMul_tmul, hatMul_tmul]; abel }
  obtain ⟨f, hf⟩ := Module.projective_lifting_property P.mkQ F P.mkQ_surjective
  refine ⟨f, fun a => ?_⟩
  have h1 := (key _ _).1 (LinearMap.congr_fun hf a)
  convert Submodule.sub_mem _ (hc a) h1 using 1
  abel
end GlobalTheory.LevelCompare
