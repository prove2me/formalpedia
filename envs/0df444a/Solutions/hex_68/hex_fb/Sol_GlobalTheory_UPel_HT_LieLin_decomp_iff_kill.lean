-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieLin.decomp_iff_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:35:15.370573+00:00
-- url     : https://prove2.me/submissions/c5dff416-e510-43eb-893c-d54933b1d57b

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_f1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionOfBasicOpenCover
import Definitions.hex_64.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenDecompositionIffShiftedProductsKillComaxima
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_b8.hex_32.Thm_GlobalTheory_UPel_HT_LieLin_mem_eigSub
import Theorems.hex_2b.hex_84.Thm_GlobalTheory_UPel_HT_LieLoc_decomp_of_kill
import Theorems.hex_88.hex_85.Thm_GlobalTheory_UPel_HT_LieLoc_kill_of_decomp
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin
namespace GlobalTheory.UPel.HT.LieLin
theorem _root_.solution : ∀ (O T V : Type) [CommRing O] [CommRing T] [AddCommGroup V] [Module T V]
  (ψ : O →+* Module.End T V) (a : ℕ)
  (τ : Fin a → (O →+* T)), (∀ i j, i ≠ j → Ideal.span (Set.range fun x => τ i x - τ j x) = ⊤) → ∀ v : V,
    ((∃ w : Fin a → V, (∀ i, w i ∈ eigSub ψ (τ i)) ∧ v = ∑ i, w i) ↔
      ∀ c : Fin a → O, (List.ofFn fun i => ψ (c i) - algebraMap T (Module.End T V) (τ i (c i))).prod v = 0) := by
  intro O T V _ _ _ _ ψ a τ hτ v
  constructor
  · rintro ⟨w, hw, hv⟩ c
    exact GlobalTheory.UPel.HT.LieLoc.kill_of_decomp ψ τ v w (fun i c => mem_eigSub.1 (hw i) c) hv c
  · intro h
    obtain ⟨w, hw, hv⟩ := GlobalTheory.UPel.HT.LieLoc.decomp_of_kill ψ τ hτ v h
    exact ⟨w, fun i => mem_eigSub.2 (hw i), hv⟩
end GlobalTheory.UPel.HT.LieLin
