-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_sim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:08:17.621176+00:00
-- url     : https://prove2.me/submissions/1c0657b5-00e3-4977-b784-a956da39a1c8

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_a0.hex_2d.Thm_GlobalTheory_LevelCompare_map_mem_mulSub
import Theorems.hex_ee.hex_fa.Thm_GlobalTheory_LevelCompare_tmul_mem_mulSub_iff
import Theorems.hex_45.hex_82.Thm_GlobalTheory_LevelCompare_mulSub_mul_le
import Theorems.hex_c3.hex_03.Thm_GlobalTheory_LevelCompare_hatForm_tmul
import Theorems.hex_78.hex_b7.Thm_GlobalTheory_LevelCompare_red_hatForm
import Theorems.hex_a6.hex_63.Thm_GlobalTheory_LevelCompare_exists_lift
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {u : Lhat D ≃ₗ[Zhat] Lhat D} {ν : Zhatˣ} (hu : IsSimil u ν) : ∃ g : Sim D, Matches g u := by
  have h1 : ∀ n : ℕ, ∃ f : D.La →ₗ[𝓞 E] D.La, 0 < n → ∀ a, u (1 ⊗ₜ a) - 1 ⊗ₜ f a ∈ mulSub D n := fun n => by
    by_cases hn : 0 < n
    · exact (exists_lift u.toLinearMap hu.1 hn).imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hn⟩
  have h2 : ∀ n : ℕ, ∃ k : ℤ, ∀ hn : 0 < n, (k : ZMod n) = Zhat.red ⟨n, hn⟩ ν := fun n => by
    by_cases hn : 0 < n
    · exact (ZMod.intCast_surjective (n := n) (Zhat.red ⟨n, hn⟩ ν)).imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hn⟩
  choose f hf using h1
  choose k hk using h2
  refine ⟨⟨f, k, fun n m hn hm a => ?_, fun n hn => ?_, fun n hn a b => ?_⟩, hf⟩
  · rw [← tmul_mem_mulSub_iff hn]
    convert Submodule.sub_mem _ (hf n hn a) (mulSub_mul_le n m (hf _ (Nat.mul_pos hn hm) a)) using 1
    simp [TensorProduct.tmul_sub]
  · obtain ⟨f', hf'⟩ := exists_lift u.symm.toLinearMap (fun c x => u.injective (by simp [hu.1])) hn
    refine ⟨f', fun a => ⟨?_, ?_⟩⟩
    · rw [← tmul_mem_mulSub_iff hn, ← Submodule.neg_mem_iff]
      convert Submodule.add_mem _ (map_mem_mulSub u.symm.toLinearMap (hf n hn a)) (hf' (f n a)) using 1
      simp [TensorProduct.tmul_sub]
    · rw [← tmul_mem_mulSub_iff hn, ← Submodule.neg_mem_iff]
      convert Submodule.add_mem _ (map_mem_mulSub u.toLinearMap (hf' a)) (hf n hn (f' a)) using 1
      simp [TensorProduct.tmul_sub]
  · have h3 := red_hatForm (n := ⟨n, hn⟩) (hf n hn a) (hf n hn b)
    rw [hu.2, map_mul, hatForm_tmul, map_intCast] at h3
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, hk n hn, sub_eq_zero]
    exact h3.symm
end GlobalTheory.LevelCompare
