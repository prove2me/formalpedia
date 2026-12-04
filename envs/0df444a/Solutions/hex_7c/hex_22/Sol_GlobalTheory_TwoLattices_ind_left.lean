-- Prove2me | solution 1 for GlobalTheory.TwoLattices.ind_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:35:36.70909+00:00
-- url     : https://prove2.me/submissions/5d8669e9-c32f-44d1-b2d8-f9059ebe2bc3

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
namespace GlobalTheory.TwoLattices
theorem _root_.solution {Δ H : Subgroup G} {x δ : G} (hδ : δ ∈ Δ) (g : G) : ind Δ H x (δ * g) = ind Δ H x g := by
  unfold ind
  refine if_congr ⟨fun ⟨a, ha, k, hk, e⟩ => ⟨δ⁻¹ * a, Δ.mul_mem (Δ.inv_mem hδ) ha, k, hk, ?_⟩,
    fun ⟨a, ha, k, hk, e⟩ => ⟨δ * a, Δ.mul_mem hδ ha, k, hk, by rw [e]; group⟩⟩ rfl rfl
  rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group
end GlobalTheory.TwoLattices
